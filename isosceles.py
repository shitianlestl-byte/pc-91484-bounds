"""Reflection-symmetric case. Standard Python 3.10+. Exact polynomial arithmetic."""
from independent import Poly,poly,X,Y,Z,ex
from functools import cache
from pathlib import Path

t,k,u=(Poly({j:1}) for j in (X,Y,Z)) # u = 4 a
def sub(f,T=t,K=k,U=u):
    return sum(z*T**ex(i,X)*K**ex(i,Y)*U**ex(i,Z) for i,z in f.items())
def pos(name,p,constant=True):
    assert p and min(p.values())>0 and (not constant or p.get(0,0)>0), name
    print(name,'support',len(p),'degrees',tuple(max(ex(i,j) for i in p) for j in (X,Y,Z)),
          'min',min(p.values()))
def jacobian():
    # Height = hn/hd, squared ratio = bn/[64(t+2)^3].
    C=t*t*(t+3)
    W=4+u*t*(t+3)*(1-k)
    hn=4*(t*(k+1)+1)-u*C*k*k
    hd=4*C*(1+k)**2
    N=2*k*t*t+3*k*t+2*t*t+6*t+6
    M=2*u*k*C+4*(k*t+t+2)
    assert hn.diff(X)*hd-hn*hd.diff(X)==-16*t*(1+k)**2*N
    assert hn.diff(Y)*hd-hn*hd.diff(Y)==-4*C*(1+k)*M
    bn=k*k*C*W**3
    L=k*((t+2)*((3*t+6)*W+3*t*(t+3)*W.diff(X))-3*t*(t+3)*W)
    R=2*W+3*k*W.diff(Y)
    G=M*L-4*(t+2)*(1+k)*N*R
    assert ((t+2)*bn.diff(X)-3*bn)*M*t*(t+3)-4*(t+2)*bn.diff(Y)*N*(1+k)==k*W**2*C*G
    assert max(ex(i,Y) for i in G)==3
    pos('negative constant',-sub(G.coeff(Y,0),1+t,k,1+u))
    pos('negative leading',-sub(G.coeff(Y,3),1+t,k,1+u))
    # At height zero u=4(t(k+1)+1)/(C*k^2).
    A,B=4*(t*(k+1)+1),C*k*k
    assert max(ex(i,Z) for i in G)==2
    lim=sum(G.coeff(Z,j)*A**j*B**(2-j) for j in range(3))
    pos('positive at height zero',lim,False)
    V=4*(1+k)*N*G.diff(Y)-t*(t+3)*M*G.diff(X)
    assert max(ex(i,Y) for i in V)==4
    return G,V

def resultant(g,v):
    # 7 by 7 Sylvester determinant in k, computed by row expansion.
    rows=[]
    for p,d in [(g,3),(v,4)]:
        r=[p.coeff(Y,i) for i in range(d,-1,-1)]
        for j in range(7-d):
            rows.append([poly(0)]*j+r+[poly(0)]*(6-d-j))
    @cache
    def det(cols):
        if not cols:return poly(1)
        r=rows[7-len(cols)]
        return sum((-1)**j*r[c]*det(cols[:j]+cols[j+1:])
                   for j,c in enumerate(cols) if r[c])
    return det(tuple(range(7)))
def check():
    G,V=jacobian()
    lean=Path(__file__).with_name('Iso.lean').read_text(encoding='utf-8')
    for j in range(4):
        c=G.coeff(Y,j)
        for name,f in [('g',c),('h',c.diff(X))]:
            terms=' + '.join('('+str(b)+')*t^'+str(ex(i,X))+'*u^'+str(ex(i,Z)) for i,b in sorted(f.items()))
            assert ('  let '+name+str(j)+' : Int := '+terms+'\n') in lean
    print('Lean input coefficients and derivatives: OK')
    g,v=sub(G,1+t,k,1+u),sub(V,1+t,k,1+u)
    for f,e,h,b in [(g,7,2,19),(v,11,3,30)]:
        assert max(ex(i,X) for i in f)<=e and max(ex(i,Z) for i in f)<=h
        assert sum(abs(i) for i in f.values())<2**b
    d=resultant(g,v)
    pos('negative Sylvester',-d,False)
    assert d.get(Z,0)<0
    # Check the axis derivative in the variables k, H=t, u=4 times the squared altitude.
    A=1+u*k*k+4*t*(1+k)**2
    B=u+4*t*(1+k)**2
    w=2*A*B+3*k*(A*B.diff(Y)-B*A.diff(Y))
    assert w==2*(u+4*t)*(4*t+1)+8*t*(16*t+5-u)*k+(-4*u*u-32*u*t+192*t*t+32*t)*k**2+8*t*(16*t-u)*k**3+8*t*(u+4*t)*k**4
    print('Axis derivative: OK')
if __name__=='__main__':check()
