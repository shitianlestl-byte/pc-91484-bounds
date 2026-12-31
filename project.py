"""Exact projections for the critical curve of an isosceles configuration.
Python 3.10+, python-flint 0.9.0. Run without -O.
"""
import flint
from flint import fmpz_mpoly_ctx
if not __debug__:raise RuntimeError("enable assertions")

A=fmpz_mpoly_ctx.get(['s','y','l','h'])
S,Y,L,H=A.gens()
D0=1-Y
R=1+S+L*Y**2+H
U=S+L*D0**2+H
D=R**2-4*S
W=D0**2-S
J=-2*D*U+3*H*((D0*R+2*S)*U+Y*D)+9*L*Y*W*(H+D0-S+L*Y*D0)
M=D0*D+3*(2*S-R)*W
N=D+6*L*Y*W
C=M*J.derivative(1)-2*S*N*J.derivative(0)

def geometry():
    # The normalized log ratios are m=log(u1/u2) and b=log(u3^2/(u1*u2)).
    # Here X denotes the physical abscissa. Substitute S=X^2.
    x=S
    def cv(p):return p.compose(x*x,Y,L,H)
    a,d= D0+x,D0-x
    p,q,r=cv(R)-2*x,cv(R)+2*x,cv(U)
    def row(u,v,i):
        return 2*u.derivative(i)*v+3*u*v.derivative(i)
    # Matrix columns, numerators of twice logarithmic derivatives.
    def col(i):
        return (row(a,p,i)*d*q-row(d,q,i)*a*p,
            2*row(Y,r,i)*a*p*d*q-Y*r*(row(a,p,i)*d*q+row(d,q,i)*a*p))
    ax,bx=col(0)
    ay,by=col(1)
    assert ax==4*cv(M) and ay==4*x*cv(N)
    assert ax*by-ay*bx==16*cv(J)*cv(W*D)
    # Axis and base edge factors
    G=L**2*2*Y**4-4*L**2*Y**3+3*L*Y**3+2*L**2*Y**2-5*L*H*Y**2-7*L*Y**2+5*L*H*Y+5*L*Y-L*H-L-H**2-H
    assert J.subs({0:0})==-(L*Y**2+3*Y+H-2)*G
    assert J.subs({1:0})==M.subs({1:0})*U.subs({1:0})
    f=J.subs({0:0,2:2,3:1})
    assert f.degrees()[1]==6 and f.gcd(f.derivative(1)).degrees()[1]==0
    print('Log derivatives, Jacobian, axis and base identities: OK')

def projection(b):
    # b=0 projects to y. For b>0 project to w=y+s/b, i.e. s=b*(w-y).
    if b:
        def chart(p):return p.compose(b*(S-Y),Y,L,H)
        elim,keep=1,0
    else:
        def chart(p):return p
        elim,keep=0,1
    P,Q,E=map(chart,(J,C,S*N))
    deg=int(P.degrees()[elim])
    assert deg==(6 if b else 3) and Q.degrees()[elim]>E.degrees()[elim]
    B=P.resultant(Q,elim)
    assert B.degrees()[keep]==21
    z=B.subs({2:2,3:1})
    assert z.degrees()[keep]==21 and z.gcd(z.derivative(keep)).degrees()[keep]==0
    cand=[f for f,m in B.factor()[1] if f.degrees()[keep]==14 and m==1]
    assert len(cand)==1
    F=cand[0]
    extra=1
    for f,m in B.factor()[1]:
        if f!=F and f.degrees()[keep]>0:extra*=f**m
    assert extra.degrees()[keep]==7 and (B//(extra*F)).degrees()[keep]==0
    assert (B%(extra*F)).is_zero()
    for n in range(1,deg+1):
        assert (P.resultant(Q+n*E,elim)%extra).is_zero()
    print('Projection',b,'degree 21, simple specialization, residual degree 14, terms',len(F),'removed 7, shifts',deg)
    return F
def build():
    print('python-flint',flint.__version__)
    geometry()
    return tuple(projection(i) for i in range(3))
if __name__=='__main__':build()
