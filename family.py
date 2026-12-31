"""PC-91484. Deterministic integer proof of a family bound using three projections.
This program and independent.py need only the Python standard library.
"""
from independent import A,B,C,H,ex,rebuild
from math import comb, lcm, isqrt
from itertools import product
from collections import defaultdict
from functools import cache

MAX_LEVEL,MAX_Q,MAX_DIFF=10,4,5
N=36
@cache
def weights(n):
    L=lcm(*(comb(n,i) for i in range(n+1)))
    return [L//comb(n,i) for i in range(n+1)]

def restriction(n,i,j,left,right):
    # Transform x^i*(1-x)^(n-i) under the homogeneous 2 by 2 matrix.
    x,y=left
    u,v=right
    return sum(comb(i,k)*comb(n-i,j-k)*x**(i-k)*u**k*y**(n-i-j+k)*v**(j-k)
               for k in range(max(0,i+j-n),min(j,i)+1))

def matrices(blocks,sides,lo,hi,g):
    a,b,c=sides
    geo=defaultdict(int)
    for (i,j),block in blocks.items():
        for e,t in block.items():
            geo[3*i+2*j,i,ex(e,H)]+=t*a**ex(e,A)*b**ex(e,B)*c**ex(e,C)
    return from_geo(geo,lo,hi,g)

def from_geo(geo,lo,hi,g):
    r=[[restriction(10,i,j,(lo,1),(hi,1))*8**(10-j)*weights(10)[j]
         for j in range(11)] for i in range(11)]
    p=[[restriction(N,i,j,(1,g-1),(g-1,1))*weights(N)[j]
         for j in range(N+1)] for i in range(N+1)]
    M=[[[0]*(N+1) for y in range(11)] for x in range(9)]
    for (k,i),block in {(k,i):p[k] for k,i,d in geo}.items():
        for j in range(11):
            z=sum(geo[k,i,d]*r[d][j] for d in range(11))*weights(8)[i]
            for l,t in enumerate(block):
                M[i][j][l]+=z*t
    return M

def halves(row):
    # A simultaneous dyadic subdivision. Both halves scaled by 2^degree.
    l,r=[],[]
    while row:
        l.append(row[0]<<(len(row)-1))
        r.append(row[-1]<<(len(row)-1))
        row=[a+b for a,b in zip(row,row[1:])]
    return l,r[::-1]

def children(m):
    for i,half in enumerate(zip(*(halves(col) for col in zip(*m)))):
        for j,both in enumerate(zip(*(halves(list(row)) for row in zip(*half)))):
            yield i,j,both

class Pack:
    """Exact parallel integer arithmetic. One digit per control coefficient."""
    def __init__(self,bound,rows=99):
        bits=bound.bit_length()+18*MAX_LEVEL+N*MAX_Q+MAX_DIFF+3
        self.bytes=(bits+7)//8
        self.bits=8*self.bytes
        self.mid=1<<(self.bits-1)
        self.mask=(self.mid*sum(1<<(self.bits*i) for i in range(rows)))
        self.unit=self.mask//self.mid
        self.less=self.mask-self.unit
        self.bias=self.mid*sum(1<<(self.bits*i) for i in range(N+1))
    def encode(self,M):
        return [[sum(x<<(self.bits*i) for i,x in enumerate(v)) for v in row] for row in M]
    def turn(self,mesh):
        # From a list of parameter grids of packed q values to 37 packed grids.
        n=self.bytes
        v=[(self.bias+x).to_bytes((N+1)*n,'little') for m in mesh for r in m for x in r]
        return [int.from_bytes(b''.join(x[i*n:(i+1)*n] for x in v),'little')-self.mask
                for i in range(N+1)]
    def sign(self,x):
        if ((self.less+x)&self.mask)==self.mask:return 1
        if ((self.less-x)&self.mask)==self.mask:return -1
        return 0

def var(S,lo=0,hi=N,j=0):
    """Upper bound on changes after zeros are deleted. Code 0 means unknown."""
    total=0
    a=lo
    for b in range(lo+1,hi+1):
        if b<hi and not S[j][b]: continue
        width=b-a
        if width>1 and j+1<len(S):
            width=min(width,1+var(S,a,b-1,j+1))
        x,y=S[j][a],S[j][b]
        if x and y and width%2!=int(x!=y): width-=1
        total+=width
        a=b
    return total

def upper(row,pack,limit=8,depth=0):
    d=row
    S=[]
    for j in range(MAX_DIFF+1):
        S.append([pack.sign(x) for x in d])
        if 0 not in S[-1]: break
        d=[y-x for x,y in zip(d,d[1:])]
    bound=var(S)
    if bound<=1 or depth>=MAX_Q or limit<=0:return bound
    l,r=halves(row)
    budget=min(limit,bound-1)
    a=upper(l,pack,budget,depth+1)
    if a>budget:return bound
    return min(bound,a+upper(r,pack,budget-a,depth+1))

def compatible(rows,D):
    tables=[defaultdict(list) for _ in range(3)]
    for tab,grid in zip(tables,rows):
        for x,h in grid:tab[h].append(x)
    for h in tables[0]:
        for i,j,k in product(*(t[h] for t in tables)):
            if (i*j*k<=(D-i)*(D-j)*(D-k) and
                (i+1)*(j+1)*(k+1)>=(D-1-i)*(D-1-j)*(D-1-k)):
                yield i,j,k,h

def family(blocks,p=(150,100,10),high=None):
    assert p[0]>=p[1]>=p[2]==10 and (p[0]-p[1]-p[2])**2<4*p[1]*p[2]
    high=high or (p[0]+1)//2
    assert 2*high>=p[0]
    source=[]
    for i in range(3):
        side=p[i:]+p[:i]
        g=2+isqrt(side[2]-1)+1
        assert (g-2)**2>=side[2]
        source.append(matrices(blocks,side,1,high,g))
    pack=Pack(max(abs(x) for M in source for r in M for v in r for x in v))
    grids=[{(0,0):pack.encode(M)} for M in source]
    print("Triangle",p,"H in [1,%d], all positive masses"%high)
    tested=0
    for d in range(1,MAX_LEVEL+1):
        bad=[{} for _ in grids]
        sub=0
        for s,grid in enumerate(grids):
            for (x,h),mat in grid.items():
                for i,j,w in children(mat):
                    sub+=1
                    if upper(pack.turn([w]),pack)>8:
                        bad[s][2*x+i,2*h+j]=w
        tested+=sub
        active=list(compatible(bad,1<<d))
        print("depth",d,"tests",sub,"undecided",list(map(len,bad)),
              "compatible triples",len(active),flush=True)
        if not active:
            print("COVERED:",tested,"interval tests")
            return
        if len(active)>5000:break
        grids=[{(v[i],v[3]):bad[i][v[i],v[3]] for v in active} for i in range(3)]
    raise ArithmeticError("cover incomplete")
if __name__=='__main__':family(rebuild())
