import numpy as np
from flint import fmpz_mpoly_ctx, fmpz_poly,ctx
from math import sqrt,log
import time, sys,random
from pathlib import Path
base=Path(__file__).resolve().parent

C = fmpz_mpoly_ctx.get(['X','Y','z','a','b','c','H'])
X,Y,z,a,b,c,H = C.gens()
ctx.prec=128
def generic():
    S=X+1+z
    R=c+b*z**2+(b+c-a)*z+H*S**2
    T=c*X**2+a*z**2+(a+c-b)*X*z+H*S**2
    D=b*X**2+a+(a+b-c)*X
    U=D+H*S**2
    area4=4*a*b-(a+b-c)**2
    J=-8*R*T*U+12*H*S*(X*T*U+R*U+z*R*T)+9*area4*X*z*(X*R+T+z*U)
    f=Y*R-T
    p=f.resultant(J,2)//D**2
    return R,T,U,f,J,p
R,T,V,f,J,p=generic()
def table(A,B,C0,H0):
    return [(int(i),int(3*i+2*j),int(v)) for (i,j,_,*_),v in p.subs({3:int(A),4:int(B),5:int(C0),6:int(H0)}).terms()]
def spec(M,N,t):
    xx=[0]*37
    v=[int(M)**i*int(N)**(8-i) for i in range(9)]
    for i,k,c0 in t:xx[k]+=c0*v[i]
    return xx
def jvalue(A,B,C0,H0,X0,z0):
    S=X0+1+z0
    R=C0+B*z0*z0+(B+C0-A)*z0+H0*S*S
    T=C0*X0**2+A*z0*z0+(A+C0-B)*X0*z0+H0*S*S
    U=B*X0*X0+A+(A+B-C0)*X0+H0*S*S
    return (-8+12*H0*S*(X0/R+1/T+z0/U)+9*(4*A*B-(A+B-C0)**2)*X0*z0*(X0*R+T+z0*U)/(R*T*U),U/T)
def classify(A,B,C0,H0,M,N,t=None,detail=False):
    if t is None:t=table(A,B,C0,H0)
    ar=spec(M,N,t)
    po=fmpz_poly(ar)
    roots=sorted(float(r.real) for r,m in po.complex_roots() if r.imag==0 and r.real>0 for _ in range(m))
    inside=[];between=[];far=[];problems=[]
    for t in roots:
        X0=M/N*t**3
        aa=(B+H0)*t*t-(A+H0)
        bb=t*t*(B+C0-A+2*H0*(X0+1))-(A+C0-B)*X0-2*H0*(X0+1)
        cc=C0*(t*t-X0**2)+H0*(X0+1)**2*(t*t-1)
        disc=bb*bb-4*aa*cc
        if disc<0 or aa==0:problems.append(t);continue
        e=-(bb+(1 if bb>=0 else -1)*sqrt(disc))/2
        sols=[e/aa,cc/e if e!=0 else 0]
        z0=min(sols,key=lambda zz:abs(jvalue(A,B,C0,H0,X0,zz)[0]))
        err,w=jvalue(A,B,C0,H0,X0,z0)
        if abs(err)>1e-5:problems.append(t);continue
        v=(t,X0,z0,z0*w**1.5)
        (inside if z0>0 else between if z0>-(1+X0) else far).append(v)
    if detail:return inside,between,far,problems
    return (len(inside),len(between),len(far),len(problems))
def randomgeom(rng):
    # c shortest, a>=b>=c, k = foot of apex from vertex 1 along base in units of half-length
    L=10**rng.uniform(-1.3,2.5)
    Xmax=sqrt(max(1+L,4)) * 1.5
    r=rng.uniform(0,Xmax)
    if (1-r)**2+L<4:r=1+sqrt(4-L)+abs(r-.5)
    A,B,C0=round(((1+r)**2+L)*10000),round(((1-r)**2+L)*10000),40000
    h=round(C0*10**rng.uniform(-1, min(0,log(A/(2*C0),10))))
    return A,B,C0,h
def scan(seed=0,n=500,mode=0):
    rng=random.Random(seed)
    d={}
    for i in range(n):
        if mode==0:
            A,B,C0,H0=randomgeom(rng)
        else:
            r=10**rng.uniform(-6,0)
            b0=10**rng.uniform(-5,.6)
            A,B,C0=round(1e7*(1+b0+r)),round(1e7*(1+b0)),10**7
            H0=round(C0*rng.uniform(.1,.35))
        G=(A,B,C0)
        for j in range(3):
            g=G[j:]+G[:j]+(H0,)
            tab=table(*g)
            for l in range(3):
                mu=[10**rng.uniform(-1.1,1.1),1+rng.choice([-1,1])*10**rng.uniform(-5.5,-.7),((g[1]+H0)/(g[0]+H0))**1.5*(1+rng.uniform(-.07,.07))][l]
                M,N=round(mu*10**9),10**9
                val=classify(*g,M,N,tab)
                key=(j,*val)
                if key not in d and val[0]>=7:print('rare',key,g,M,N,flush=True)
                if key not in d:d[key]=[0,g,M,N]
                d[key][0]+=1
    print('distribution')
    for k in sorted(d):print(k,d[k][0])
    import json
    (base/f'scan{mode}.json').write_text(json.dumps([[*k,*v] for k,v in d.items()]))
if __name__=='__main__':
    if len(sys.argv)>1:scan(*map(int,sys.argv[1:]))
    else:
        for g in [(100,103,106,11,104,102),(100,103,106,11,103638320518,100000000000),(400001,400000,400000,115000,100001,100000)]:
            print(g,classify(*g),classify(*g,detail=True)[0])
