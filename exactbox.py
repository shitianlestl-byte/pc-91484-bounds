"""Integer Bernstein range certificate, all boxes are used on their open interiors."""
from math import comb,lcm
from functools import cache
if not __debug__:raise RuntimeError("enable assertions")
N=14
MAXDIFF=5
MAXLEV=12
MAXQ=6
@cache
def matrix(n,l,r,d):
    m=lcm(*(comb(n,i) for i in range(n+1)))
    # d = 0 denotes the positive half-line in a monomial chart.
    if not d:return [[(m//comb(n,j)) if i==j else 0 for i in range(n+1)] for j in range(n+1)]
    return [[sum(comb(i,k)*comb(n-i,j-k)*l**(i-k)*r**k*d**(n-i)
              for k in range(max(0,i+j-n),min(j,i)+1))*(m//comb(n,j)) for i in range(n+1)] for j in range(n+1)]
def matmul(M,x):
    return [sum(v*t for v,t in zip(y,x) if v and t) for y in M]
def source(R,L,H,I):
    _,_,l,h=map(int,R.degrees())
    B=[[[0]*15 for j in range(h+1)] for i in range(l+1)]
    for (i,z,k,n),c in R.to_dict().items():
        assert not z and i<=14
        B[k][n][i]=int(c)
    for i in range(l+1):
        for j in range(h+1):B[i][j]=matmul(matrix(14,*I),B[i][j])
        B[i]=list(zip(*(matmul(matrix(h,*H),c) for c in zip(*B[i]))))
    for j in range(h+1):
        for i,p in enumerate(zip(*(matmul(matrix(l,*L),c) for c in zip(*(y[j] for y in B))))):
            B[i][j]=p
    return B
def halves(row):
    l,r=[],[]
    while row:
        l.append(row[0]<<(len(row)-1))
        r.append(row[-1]<<(len(row)-1))
        row=[a+b for a,b in zip(row,row[1:])]
    return l,r[::-1]
class Pack:
    def __init__(self,B):
        size=len(B)*len(B[0])
        self.n=(max(abs(w).bit_length() for p in B for y in p for w in y)+(len(B)+len(B[0])-2)*MAXLEV+N*(MAXQ+1)+MAXDIFF+10)//8
        self.bits=8*self.n
        self.half=1<<(self.bits-1)
        self.unit=((1<<(self.bits*size))-1)//((1<<self.bits)-1)
        self.mask=self.half*self.unit
        self.bias=self.half*((1<<(self.bits*15))-1)//((1<<self.bits)-1)
    def sign(self,x):
        # Weak control inequalities with at least one strict give a strict interior sign.
        if not x:return 0
        if ((self.mask+x)&self.mask)==self.mask:return 1
        if ((self.mask-x)&self.mask)==self.mask:return -1
        return 0
    def encode(self,M):
        return [[sum(v<<(self.bits*i) for i,v in enumerate(col)) for col in p] for p in M]
    def turn(self,m):
        n=self.n
        v=[(self.bias+x).to_bytes(n*15,'little') for r in m for x in r]
        return [int.from_bytes(b''.join(a[i*n:(i+1)*n] for a in v),'little')-self.mask for i in range(15)]
def var(S,lo=0,hi=N,j=0):
    total=0
    a=lo
    for b in range(lo+1,hi+1):
        if b<hi and not S[j][b]: continue
        width=b-a
        if width>1 and j+1<len(S):width=min(width,1+var(S,a,b-1,j+1))
        x,y=S[j][a],S[j][b]
        if x and y and width%2!=int(x!=y):width-=1
        total+=width
        a=b
    return total
def cap(row,pack,lim,dep=0):
    d=row;S=[]
    for _ in range(MAXDIFF+1):
        S.append([pack.sign(x) for x in d])
        if 0 not in S[-1]:break
        d=[y-x for x,y in zip(d,d[1:])]
    n=var(S)
    if n<=1 or dep==MAXQ or (not dep and n<=lim):return n
    l,r=halves(row)
    a=cap(l,pack,min(n-1,lim),dep+1)
    if a>lim or a>=n:return n
    v=min(n,a+cap(r,pack,min(n-1,lim)-a,dep+1))
    x,y=S[0][0],S[0][-1]
    if x and y and v%2!=int(x!=y):v-=1
    return v
def children(m):
    for i,half in enumerate(zip(*(halves(col) for col in zip(*m)))):
        for j,both in enumerate(zip(*(halves(list(row)) for row in zip(*half)))):
            yield i,j,both
def check(R,L,H,lim=2,I=(0,1,1),mode=''):
    B=source(R,L,H,I)
    p=Pack(B)
    grid=[(0,0,p.encode(B),1)]
    count=0
    record=[]
    for d in range(1,MAXLEV+1):
        z=[]; good=[]
        t=1<<d
        for x,y,m,code in grid:
            for i,j,q in children(m):
                count+=1
                n,r=x*2+i,y*2+j
                limit=lim
                if mode=='low':
                    b=H[0]*t+(H[1]-H[0])*r
                    a=L[0]*t+(L[1]-L[0])*(n+1)
                    if (a*H[2]<=b*L[2] or 2*b*L[2]>=(a+L[2]*t)*H[2]):limit=3
                cc=p.turn(q)
                child=4*code+2*i+j
                if cap(cc,p,limit)>limit and cap([v<<j0 for j0,v in enumerate(cc)],p,limit)>limit:
                    z.append((n,r,q,child))
                else:good.append(child)
        record.append(good)
        if not z:
            print('tested',count,'accepted by depth',list(map(len,record)),flush=True)
            return record,count
        grid=z
    raise ArithmeticError('unresolved cells')
def swapy(P):
    # y = (2/3)*r*w/(1+r*w), ell=1/r^2.
    from flint import fmpz_mpoly_ctx
    A=fmpz_mpoly_ctx.get(['s','y','l','h'])
    vals={}
    for (_,i,k,m),v in P.to_dict().items():
        i,k,m=map(int,(i,k,m))
        for n in range(i,15):
            key=(n,0,14+n-2*k,m)
            assert key[2]>=0
            vals[key]=vals.get(key,0)+int(v)*2**i*3**(14-i)*comb(14-i,n-i)
    return A.from_dict(vals)
