"""Build integer dyadic enclosures independently, for Check.cs. Requires python-flint."""
from independent import A,B,C,H,ex
from flint import fmpz_mpoly_ctx
from math import factorial
from collections import defaultdict
CTX=fmpz_mpoly_ctx.get(["x","y","z","v"])
x,y,z,v=CTX.gens()
def build(P,axis,central):
    s=x+y+z
    a,b,c=(150*s,100*s,10*s) if central else (150*s+y-x,100*s+z-x-y,10*s)
    tri=[a,b,c]
    a,b,c=tri[axis:]+tri[:axis]
    hi=75 if central else 77
    gap=([6,15,12] if central else [6,15,13])[axis]
    # Homogeneous numerator in t = v/(1+v), H = (8+hi*v)/(8+v)
    side=[(8+v)*a,(8+v)*b,(8+v)*c,s*(8+hi*v)]
    data=defaultdict(lambda:[0]*37)
    for (i,j),p in P.items():
        group=CTX.from_dict({tuple(ex(e,k) for k in (A,B,C,H)):n for e,n in p.items()})
        expanded=group.compose(*side)
        for (l,m,n,t),coeff in expanded.to_dict().items():
            assert l+m+n==10
            if central and l!=10:continue
            data[l,m,n,i,t][3*i+2*j]=int(coeff)
    # Restrict through iterated endpoint interpolation, zero rounding.
    def restrict(vec):
        w=[f*factorial(k)*factorial(36-k) for k,f in enumerate(vec)]
        low=[]
        for k in range(37):
            low.append(w[0]*gap**(36-k))
            w=[r*(gap-1)+s for r,s in zip(w,w[1:])]
        # low is the Bernstein polygon for [0,1/gap]. Use blossom values with
        # j copies of the upper endpoint by first applying that endpoint j times.
        high=[f*factorial(k)*factorial(36-k) for k,f in enumerate(vec)]
        ans=[]
        for j in range(37):
            a=high
            while len(a)>1:a=[r*(gap-1)+s for r,s in zip(a,a[1:])]
            ans.append(a[0])
            high=[r+(gap-1)*s for r,s in zip(high,high[1:])]
        assert ans[0]==low[-1]
        return ans
    R=list(zip(*(restrict([int(i==j) for j in range(37)]) for i in range(37))))
    triples=sorted({key[:3] for key in data},key=lambda s:(-max(s),s))
    assert len(triples)==(1 if central else 66)
    out=[]
    for i in range(9):
        for t in range(11):
            f=factorial(i)*factorial(8-i)*factorial(t)*factorial(10-t)
            for l,m,n in triples:
                p=data[l,m,n,i,t]
                out.extend(f*sum(w*h for w,h in zip(row,p) if h) for row in R)
    return out
