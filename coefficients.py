"""Positive-polynomial lemmas for one high inverse branch. Python 3.10+, no dependencies."""
from collections import defaultdict
if not __debug__: raise RuntimeError("enable assertions")

class P(dict):
    def __add__(a,b):
        d=defaultdict(int,a)
        for k,v in to_poly(b).items():d[k]+=v
        return P({k:v for k,v in d.items() if v})
    __radd__=__add__
    def __neg__(a):return P({k:-v for k,v in a.items()})
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        d=defaultdict(int)
        for (i,j),v in a.items():
            for (k,l),w in to_poly(b).items():d[i+k,j+l]+=v*w
        return P({k:v for k,v in d.items() if v})
    __rmul__=__mul__
    def __pow__(a,n):
        d=to_poly(1)
        for _ in range(n):d=d*a
        return d
def to_poly(b):
    if isinstance(b,P):return b
    return P({(0,0):b}) if b else P()

t,h=P({(1,0):1}),P({(0,1):1})
def check(name,f,face=False,degree=None):
    assert f and all(v>0 for v in f.values()),(name,min(f.values()))
    top=max(i for i,j in f)
    if degree is not None:assert top==degree
    if face:assert any(i==0 for i,j in f)
    print(name,'degree',top,max(j for i,j in f),'positive coefficients',len(f),'minimum',min(f.values()))

def sign_G(N,D,U,V):
    # R=N/D, p=R h/(1+h), v=R/(1+h), u=U/V.
    # x=2u/[5(u-1)], y=2p/[5(1+p)], z=2v/[5(1+v)].
    X,Y,Z=5*(U-V),5*(D*(1+h)+N*h),5*(D*(1+h)+N)
    b=X*Y*Z
    A,B,C=2*U*Y*Z,2*N*h*X*Z,2*N*X*Y
    T=A+B+C
    W=7*T*b-5*(A*A+B*B+C*C)
    # 15 b^2 D V [ (R-u)*((7/5)T0-sum x_i^2) + (2/3)T0^2 ].
    return 3*(N*V-U*D)*W+10*D*V*T*T

def run():
    check('G at u=5/3',sign_G(t,1,5,3))
    n,d=t,1+t
    U,V=100*d*d+33*n*n,60*d*d
    check('minus G at small-R cap',-sign_G(n,d,U,V))
    check('minus G at large-R cap',-sign_G(1+t,1,2+t,1),True)
    # 8 d^3 V^3 (5d+2n) * [2 f(R/2)-g(U/V)-(5/2)R/(1+2R/5)]
    f=n*(3*n+10*d)*(n+2*d)
    g=U*(3*U-5*V)*(U-V)
    check('small-R slope',f*V**3*(5*d+2*n)-4*g*d**3*(5*d+2*n)-100*n*d**3*V**3,degree=10)
    # Matched high and low, ratio parameter w=L/K>1.
    def pair(L,K):
        B=sum(L**i*K**(4-i) for i in range(5))
        X=L**3*(L+K)
        Z=K**3*(L+K)
        assert X**2*(B-X)**3==Z**2*(B-Z)**3
        return B,X,Z
    B,X,Z=pair(1+t,1)
    A,C=5*X-2*B,2*B-5*Z
    check('high above turn',A)
    check('low below turn',C)
    check('pair separation',16*A*C-45*X*C+45*Z*A)
    check('two high threshold',4*(2*X+Z)**2+3*(2*X*X+Z*Z)-6*(2*X+Z)*B)
    B,X,Z=pair(1+2*t,1+t)
    check('one high threshold',6*(X+2*Z)*B-3*(X*X+2*Z*Z)-4*(X+2*Z)**2)
if __name__=='__main__': run()
