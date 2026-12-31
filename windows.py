"""Degree-36 critical-point windows on two reflected mass-ratio graphs."""
from independent import rebuild,ex,A,B,C,H
from flint import fmpz_mpoly_ctx
from collections import defaultdict
from pathlib import Path
from exactbox import halves, var
from math import comb,lcm
M=fmpz_mpoly_ctx.get(['a','h','u','w'])
a,h,u,w=M.gens()
def prep(P,neg):
 # In the reflected window, X=(1+w)^3 and Y=u*(1+w)^2.
 # In the other window, X=u*(1+w)^3 and Y=(1+w)^2.
 D=defaultdict(int)
 for (i,j),f in P.items():
    for e,c in f.items():
        D[(ex(e,A)+ex(e,B),ex(e,H),j if neg else i,3*i+2*j)]+=c*4**ex(e,C)
 return M.from_dict(dict(D)).compose(a,h,u,1+w)
def shift(F,k,lo,hi,d):
 # Bounded interval (lo+hi*y)/(d*(1+y)). For a ray use (lo+y)/d.
 n=int(F.degrees()[k])
 def z(i,j):
    if hi is None:return d**(n-i)*lo**(i-j)*comb(i,j) if j<=i else 0
    return sum(lo**(i-v)*hi**v*d**(n-i)*comb(i,v)*comb(n-i,j-v) for v in range(max(0,i+j-n),min(i,j)+1))
 Z=[[z(i,j) for j in range(n+1)] for i in range(n+1)]
 D=defaultdict(int)
 for key,c in F.to_dict().items():
    i=key[k]
    for j,b in enumerate(Z[i]):
        if b:D[key[:k]+(j,)+key[k+1:]]+=c*b
 return M.from_dict(dict(D))
class Tree:
 def __init__(self,F,lim):
    dim=self.dim=list(map(int,F.degrees()[:3]))
    self.lim=lim
    assert F.degrees()[3]==36 and dim==[6,5,6 if lim==2 else 8]
    N=(dim[0]+1)*(dim[1]+1)*(dim[2]+1)
    W=[]
    for d in dim+[36]:
        a=lcm(*(comb(d,i) for i in range(d+1)))
        W.append([a//comb(d,i) for i in range(d+1)])
    X=[[0]*37 for i in range(N)]
    for (i,j,k,t),c in F.to_dict().items():
        X[(i*(dim[1]+1)+j)*(dim[2]+1)+k][t]=int(c)*W[0][i]*W[1][j]*W[2][k]*W[3][t]*2**(36-int(t))
    bits=max(abs(t).bit_length() for p in X for t in p)
    self.nbytes=(bits+sum(dim)*12+36*7+5+10)//8
    b=self.bits=8*self.nbytes
    self.mask=(1<<(b-1))*(((1<<(N*b))-1)//((1<<b)-1))
    self.bias=(1<<(b-1))*(((1<<(37*b))-1)//((1<<b)-1))
    self.M=[sum(v<<(b*i) for i,v in enumerate(p)) for p in X]
    self.cut=[]
    for d in range(3):
        skip=1
        for v in dim[d+1:]:skip*=v+1
        self.cut.append([list(range(i,i+skip*(dim[d]+1),skip)) for i in range(N) if (i//skip)%(dim[d]+1)==0])
 def split(self,M,d):
    L=[0]*len(M);R=L[:]
    for ids in self.cut[d]:
        a,b=halves([M[i] for i in ids])
        for j,x,y in zip(ids,a,b): L[j]=x;R[j]=y
    return L,R
 def sign(self,x):
    if not x:return 0
    if ((self.mask+x)&self.mask)==self.mask:return 1
    if ((self.mask-x)&self.mask)==self.mask:return -1
    return 0
 def turn(self,M):
    n=self.nbytes
    X=[(self.bias+v).to_bytes(n*37,'little') for v in M]
    return [int.from_bytes(b''.join(v[i*n:(i+1)*n] for v in X),'little')-self.mask for i in range(37)]
 def upper(self,row,lim,d):
    S=[];v=row
    for j in range(6):
        S.append([self.sign(x) for x in v])
        if not 0 in S[-1]:break
        v=[y-x for x,y in zip(v,v[1:])]
    n=var(S,0,36)
    if n<=lim or not d or n<=1:return n
    l,r=halves(row)
    a=self.upper(l,lim,d-1)
    if a>lim:return n
    k=min(n,a+self.upper(r,lim-a,d-1))
    x,y=S[0][0],S[0][-1]
    if x and y and k%2!=int(x!=y):k-=1
    return k
 def bound(self,m):
    row=self.turn(m)
    for scale in [0,1,-1,2,-2,3]:
        v=[x<<((36-j)*(-scale) if scale<0 else j*scale) for j,x in enumerate(row)]
        n=self.upper(v,self.lim,0)
        if n<=self.lim:return n
    for scale in [0,1,-1]:
        v=[x<<((36-j)*(-scale) if scale<0 else j*scale) for j,x in enumerate(row)]
        n=self.upper(v,self.lim,4)
        if n<=self.lim:return n
    return n
 def df(self,m,path='',depth=(0,0,0)):
    self.steps+=1
    u=self.bound(m)
    if u<=self.lim:
        self.leaves.append(path);return
    order=[2,0,2,1,0,2,0,1,2,0,2,1]*3
    j=order[len(path)]
    if depth[j]>=12:raise ValueError('remaining: '+path+' '+str(u))
    for k,a in enumerate(self.split(m,j)):
        self.df(a,path+str(k),tuple(x+(i==j) for i,x in enumerate(depth)))

 def run(self):
    self.steps=0
    self.leaves=[]
    self.df(self.M)
    table=[[] for _ in range(max(map(len,self.leaves)))]
    for path in self.leaves:
        assert path
        table[len(path)-1].append(int("1"+path,2))
    print("Cap",self.lim,"tests",self.steps,"leaves",len(self.leaves),"depth",len(table),flush=True)
    return table

def windows():
    P=rebuild()
    out=[]
    for neg in [False,True]:
        F=prep(P,neg)
        # a = 3.7 + 2.5*A, H=(108+128*B)/(100*(1+B)).
        F=shift(shift(F,0,37,None,10),1,108,128,100)
        # The mass parameter starts at 1.03 or 1.019.
        if neg:
            G=shift(F,2,1019,None,1000).compose(25*a,h,200*u,w)
        else:
            G=shift(F,2,103,None,100).compose(25*a,h,20*u,w)
        out.append(Tree(G,2 if neg else 5).run())
    return "def tables : List (List (List Nat)) := "+str(out)

if __name__=="__main__":
    assert windows()+"\n" in Path(__file__).with_name("Windows.lean").read_text(encoding="utf-8")
    print("Both windows agree with the Lean cover.")
