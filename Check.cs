// Optional second verifier. Exact fixed-point intervals. Compile with PowerShell Add-Type.
using System;
using System.IO;
using System.Collections.Generic;
using System.Linq;
using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Runtime.InteropServices;
using System.Threading.Tasks;
using System.Buffers;

public static class Check91484 {
    const long B=1L<<60, M=B-1;
    [StructLayout(LayoutKind.Sequential)]
    struct Z {
        public long l,m,h;
        public Z(long lo,long mid,long hi){ l=lo; m=mid; h=hi; }
    }
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static Z Mean(Z a,Z b) {
        long h=a.h+b.h, m=a.m+b.m+((h&1)<<60), l=a.l+b.l+((m&1)<<60);
        m+=(l>>61)*2;
        return new Z((l>>1)&M,(m>>1)&M,(h>>1)+(m>>61));
    }
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static Z Sub(Z a,Z b) {
        long l=a.l-b.l, m=a.m-b.m+(l>>60);
        return new Z(l&M,m&M,a.h-b.h+(m>>60));
    }
    static int Sign(Z a,long error) {
        if(a.h>0 || (a.h==0 && (a.m!=0 || a.l>error))) return 1;
        if(a.h< -1 || (a.h== -1 && (a.m!=M || a.l<B-error))) return -1;
        return 0;
    }
    // Split rows of length d+1 with stride 'stride'. Scale has already been chosen.
    static void Both(Z[] p, int length, int d, int stride, Z[] left, Z[] right) {
        Span<Z> temp=stackalloc Z[37];
        for(int block=0;block<length;block+=(d+1)*stride)
        for(int i=block;i<block+stride;i++) {
            for(int k=0;k<=d;k++) temp[k]=p[i+k*stride];
            for(int j=0;j<=d;j++){
                left[i+j*stride]=temp[0];
                right[i+(d-j)*stride]=temp[d-j];
                for(int k=0;k<d-j;k++) temp[k]=Mean(temp[k],temp[k+1]);
            }
        }
    }
    static int Changes(int[,] s,int row,int lo,int hi,int max) {
        int bound=0;
        while(lo<hi) {
            int end=lo+1;
            while(end<hi && s[row,end]==0)end++;
            int n=end-lo;
            if(n>1 && row<max)n=Math.Min(n,1+Changes(s,row+1,lo,end-1,max));
            int prod=s[row,lo]*s[row,end];
            if((prod==1 && n%2==1)||(prod== -1 && n%2==0))n--;
            bound+=n; lo=end;
        }
        return bound;
    }
    static readonly ArrayPool<Z> pool=ArrayPool<Z>.Shared;
    static int Cap(Z[] p,int size,int lim,int depth) {
        // All levels combined incur at most 1+13*18+4*36=379 units before differences.
        int[,] signs=new int[6,37];
        Span<Z> tmp=stackalloc Z[37];
        for(int i=0;i<size;i+=37) {
            p.AsSpan(i,37).CopyTo(tmp);
            for(int j=0;j<=5;j++){
                for(int k=0;k<37-j;k++){
                    if(i==0 || signs[j,k]!=0){
                        int z=Sign(tmp[k],379L<<j);
                        signs[j,k]=(i==0 || z==signs[j,k])?z:0;
                    }
                }
                if(j<5) for(int k=0;k<36-j;k++)tmp[k]=Sub(tmp[k+1],tmp[k]);
            }
        }
        int n=Changes(signs,0,0,36,5);
        if(n<=1 || depth==4 || lim<=0) return n;
        lim=Math.Min(lim,n-1);
        Z[] l=pool.Rent(size), r=pool.Rent(size);
        Both(p,size,36,1,l,r);
        int a=Cap(l,size,lim,depth+1);
        pool.Return(l);
        if(a<=lim)n=Math.Min(n,a+Cap(r,size,lim-a,depth+1));
        pool.Return(r);
        return n;
    }
    static bool Ok(Z[] p,int K) {
        return Cap(p,K*99*37,8,0)<=8;
    }
    sealed class Node {
        public int s,i,j;
        public Z[] w;
        public Node(int side,int x,int y,Z[] data){s=side;i=x;j=y;w=data;}
    }
    public static string Run(string file, int K, int threads=5) {
        if(!BitConverter.IsLittleEndian || (K!=1 && K!=66))throw new Exception();
        int len=37*99*K;
        var todo=new List<Node>();
        var timer=Stopwatch.StartNew();
        using(var fs=File.OpenRead(file)){
            if(fs.Length!=3L*24*len)throw new Exception("bad control file length");
            for(int i=0;i<3;i++){
                var a=pool.Rent(len);
                fs.ReadExactly(MemoryMarshal.AsBytes(a.AsSpan(0,len)));
                for(int v=0;v<len;v++){
                    var z=a[v];
                    if(z.l<0 || z.l>=B || z.m<0 || z.m>=B || z.h< -(1L<<49) || z.h>=(1L<<49))
                        throw new Exception("bad control digit");
                }
                todo.Add(new Node(i,0,0,a));
            }
        }
        int total=0;
        for(int level=1;level<=13;level++){
            int D=1<<level;
            var bad=new List<Node>();
            var opts=new ParallelOptions{MaxDegreeOfParallelism=threads};
            Parallel.ForEach(todo,opts,t=>{
                var a=new[]{pool.Rent(len),pool.Rent(len)};
                Both(t.w,len,8,11*K*37,a[0],a[1]);
                pool.Return(t.w);
                for(int u=0;u<2;u++){
                    var b=new[]{pool.Rent(len),pool.Rent(len)};
                    Both(a[u],len,10,K*37,b[0],b[1]);
                    pool.Return(a[u]);
                    for(int v=0;v<2;v++){
                        if(Ok(b[v],K))pool.Return(b[v]);
                        else lock(bad)bad.Add(new Node(t.s,2*t.i+u,2*t.j+v,b[v]));
                    }
                }
            });
            // Cross-multiply the ranges of two mass ratios against the reciprocal of the third.
            int remain=0;
            var active=new HashSet<Node>();
            foreach(var g in bad.GroupBy(t=>t.j)){
                var sets=Enumerable.Range(0,3).Select(s=>g.Where(t=>t.s==s).ToList()).ToList();
                foreach(var a in sets[0])foreach(var b in sets[1])foreach(var c in sets[2]){
                    long x=a.i, y=b.i, z=c.i;
                    if(x*y*z>(D-x)*(D-y)*(D-z))continue;
                    if((x+1)*(y+1)*(z+1)<(D-1-x)*(D-1-y)*(D-1-z))continue;
                    remain++;
                    active.Add(a);active.Add(b);active.Add(c);
                }
            }
            total+=todo.Count*4;
            Console.WriteLine("level {0} cells {1} uncertain {2} compatible {3} elapsed {4:F2}s",
                level,todo.Count*4,bad.Count,remain,timer.Elapsed.TotalSeconds);
            foreach(var b in bad)if(!active.Contains(b))pool.Return(b.w);
            todo=active.ToList();
            if(remain==0)return "COVERED. Parameter boxes "+total+", shape controls per box "+K;
            if(remain>1800)throw new Exception("too many unresolved boxes");
        }
        throw new Exception("incomplete");
    }
}
