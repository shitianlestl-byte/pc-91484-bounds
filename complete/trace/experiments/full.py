import numpy as np
from flint import fmpz_mpoly_ctx,fmpz_poly,ctx
import time, sys,random
from pathlib import Path
base=Path(__file__).resolve().parent
ctx.prec=120
M=fmpz_mpoly_ctx.get(['q','t'])
q,t=M.gens()
def rays(a,b,c,H,m,n,o):
    X=m*q**3
    z=o*t**3
    S=X+n+z
    R=c*n*n+b*z**2+(b+c-a)*n*z+H*S**2
    T=c*X**2+a*z**2+(a+c-b)*X*z+H*S**2
    U=b*X**2+a*n*n+(a+b-c)*X*n+H*S**2
    f=q**2*R-T
    g=t**2*U-T
    D=b*X**2+a*n*n+(a+b-c)*X*n
    p=f.resultant(g,1)
    assert not p%D**3
    p=p//D**3
    return f,g,D,p
def get(abc,H,mass):
    a,b,c=abc;m,n,o=mass
    f,g,D,p=rays(a,b,c,H,m,n,o)
    u=fmpz_poly([int(p[(i,0)]) for i in range(47)])
    roots=sorted(float(r.real) for r,k in u.complex_roots() if r.imag==0 for _ in range(k))
    pts=[]
    for v in roots:
        X=m*v**3
        aa=(b+H)*v*v-(a+H)
        bb=v*v*(b+c-a)*n-(a+c-b)*X+2*H*(X+n)*(v*v-1)
        cc=c*((v*n)**2-X**2)+H*(X+n)**2*(v*v-1)
        zs=np.roots([aa,bb,cc])
        def check(z):
            T=c*X**2+a*z**2+(a+c-b)*X*z+H*(X+n+z)**2
            U=b*X**2+a*n*n+(a+b-c)*X*n+H*(X+n+z)**2
            return abs(abs(z/o)**(2/3)*U-T)/abs(T)
        if len(zs)==0:continue
        z=min(zs,key=check)
        if check(z)>1e-5:continue
        pts.append([v,np.cbrt(z.real/o)])
    return np.array(pts),u
def show(abc,H,mass):
    pts,u=get(abc,H,mass)
    print(abc,H,mass,len(pts),sum(pts[:,0]>0),sum((pts[:,0]>0)&(pts[:,1]>0)))
    print(np.round(pts,4))
    a=[x>0 for x in u.coeffs() if x]
    print('var',sum(x!=y for x,y in zip(a,a[1:])))
if __name__=='__main__':
    for g in [([20,21,22],2,[22,21,20]),([100,103,106],11,[104,102,100]),([500,500,400],112,[101,100,135]),([1000,501,110],39,[234,211,190])]:
        show(*g)
