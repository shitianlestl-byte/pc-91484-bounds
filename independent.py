"""Second calculation for PC-91484. Standard Python only. Run without -O."""
from collections import defaultdict
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Coordinates occupy separate bytes. Even before cancellation no product
# in rebuild exceeds degree 64 in any one variable (total degree <= 64).
X,Y,Z,A,B,C,H = (1 << (8*i) for i in range(7))
def ex(n, mask):
    return n // mask % 256

class Poly(dict):
    def __add__(p,q):
        r=Poly(p)
        for k,x in poly(q).items():
            t=r.get(k,0)+x
            if t: r[k]=t
            elif k in r: del r[k]
        return r
    __radd__=__add__
    def __neg__(p): return Poly({k:-v for k,v in p.items()})
    def __sub__(p,q): return p+(-q)
    def __rsub__(p,q): return -p+q
    def __mul__(p,q):
        q=poly(q)
        d=defaultdict(int)
        for i,t in p.items():
            for j,v in q.items(): d[i+j]+=t*v
        return Poly({k:v for k,v in d.items() if v})
    __rmul__=__mul__
    def __pow__(p,n):
        r=poly(1)
        for _ in range(n): r=r*p
        return r
    def diff(p,k):
        return Poly({i-k:x*ex(i,k) for i,x in p.items() if ex(i,k)})
    def coeff(p,k,j):
        return Poly({i-k*j:x for i,x in p.items() if ex(i,k)==j})
def poly(t):
    if isinstance(t,Poly): return t
    return Poly({0:t}) if t else Poly()

def rebuild():
    x,y,z,a,b,c,h=(Poly({i:1}) for i in (X,Y,Z,A,B,C,H))
    s=x+1+z
    R=c+b*z**2+(b+c-a)*z+h*s**2
    T=c*x**2+a*z**2+(a+c-b)*x*z+h*s**2
    V=b*x**2+a+(a+b-c)*x
    L=V+h*s**2
    # Differentiate the two ratios in the affine chart, without a radial row.
    def wedge(U,V):
        return U.diff(X)*V.diff(Z)-U.diff(Z)*V.diff(X)
    J=(4*R*T*L+6*x*L*(T*R.diff(X)-R*T.diff(X))
       +6*z*R*(T*L.diff(Z)-L*T.diff(Z))
       +9*x*z*(T*wedge(R,L)-L*wedge(R,T)-R*wedge(T,L)))
    assert J==(-8*R*T*L+12*h*s*(x*T*L+R*L+z*R*T)
               +9*(4*a*b-(a+b-c)**2)*x*z*(x*R+T+z*L))
    D=[J.coeff(Z,i) for i in range(7)]
    assert D[6]==4*h*(a+h)*(b+h) and all(ex(i,Z)<=6 for i in J)
    F=y*R-T
    w,v,u=(F.coeff(Z,i) for i in range(3))
    # Norm in the quadratic algebra. S[k]=u^k*(root1^k+root2^k).
    S=[poly(2),-v]
    for k in range(2,7):
        S.append(-v*S[-1]-u*(w*S[-2]))
    N=poly(0)
    for i in range(7):
        for j in range(i,7):
            p=D[i]*D[j]
            if i!=j: p=p*S[j-i]
            for k in range(i): p=p*w
            for k in range(6-j): p=p*u
            N=N+p
    r=N
    out=poly(0)
    while r:
        n=max(ex(i,X) for i in r)
        leading=r.coeff(X,n)
        assert n>=4 and all(ex(i,B)>=2 for i in leading)
        q=Poly({i-2*B+(n-4)*X:t for i,t in leading.items()})
        r=r-q*(V**2)
        out+=q
    assert out*(V**2)==N
    assert len(out)==6904
    def edge(a,b):
        return 144*a**3*h**2*(a+h)*(a+4*h)*(a*c**2+h*(a-b+c)**2)
    blocks=defaultdict(Poly)
    for n,t in out.items():
        i,j=ex(n,X),ex(n,Y)
        assert not ex(n,Z) and sum(ex(n,k) for k in (A,B,C,H))==10
        blocks[i,j][n-i*X-j*Y]=t
    assert len(blocks)==57 and blocks[0,0]==edge(a,b) and blocks[8,6]==edge(b,a)
    rows=defaultdict(dict)
    for (i,j),p in blocks.items(): rows[3*i+2*j][i]=(-1)**i*p
    assert set(rows)==set(range(37))-{1,35}
    for k,row in rows.items():
        assert sorted(row)==list(range(min(row),max(row)+1,2))
        assert len(row)<=(3 if k==18 else 2)
    print("Ratio Jacobian, quadratic norm, exact quotient, both endpoints: OK")
    print("P: %d blocks, %d integer terms"%(len(blocks),len(out)),flush=True)
    return blocks

def compare(blocks,path):
    import json
    if path=='--cross':
        from verify import build
        old=[[i,(k-3*i)//2,0,*map(int,e),int(v)*(-1)**k]
             for k,row in build().items() for i,p in row for e,v in p.to_dict().items()]
    else:
        with open(path,encoding='utf-8') as f: old=json.load(f)
    current=[[i,j,0,ex(n,A),ex(n,B),ex(n,C),ex(n,H),v]
             for (i,j),p in blocks.items() for n,v in p.items()]
    assert sorted(old)==sorted(current)
    print("All terms agree with the reference calculation")

if __name__=="__main__":
    blocks=rebuild()
    if len(sys.argv)>1: compare(blocks,sys.argv[1])
