from full import *
import cmath
def allpts(abc,H,mass):
    a,b,c=abc;m,n,o=mass
    f,g,D,p=rays(a,b,c,H,m,n,o)
    u=fmpz_poly([int(p[(i,0)]) for i in range(47)])
    roots=[complex(r) for r,k in u.complex_roots() for _ in range(k)]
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
            return abs((z/o)**2*U**3-T**3)/(abs(T)**3)
        if len(zs)==0:continue
        z=min(zs,key=check)
        if check(z)>1e-3:continue
        T=c*X**2+a*z**2+(a+c-b)*X*z+H*(X+n+z)**2
        U=b*X**2+a*n*n+(a+b-c)*X*n+H*(X+n+z)**2
        t=z/o*U/T
        pts.append([v,1,t])
    return np.array(pts)
def show(abc,H,mass):
    w=allpts(abc,H,mass)
    angles=np.max(abs(np.angle(w/np.roll(w,1,axis=1))),axis=1)*180/np.pi
    l=w**3*np.array(mass)
    s=l.sum(axis=1)[:,None]
    y=l/s
    rr=np.sum(w*np.array(mass),axis=1)[:,None]
    t=w/rr
    print(abc,H,mass,len(w),'#ang<90',sum(angles<90),'min-angle',np.round(np.sort(angles)[:13],2))
    print('bary',sum(np.min(y.real,axis=1)>0),'normed',sum(np.min(t.real,axis=1)>0))
    ids=np.argsort(angles)
    for i in ids[:13]:
        if w[i,0].imag<0 or abs(w[i,0].imag)<1e-7:continue
        print(round(angles[i],2),w[i].round(3), y[i].round(3))
if __name__=='__main__':
 for g in [([20,21,22],2,[22,21,20]),([100,103,106],11,[104,102,100]),([500,500,400],112,[101,100,135]),([1000,501,110],39,[234,211,190]),([101,102,103],99,[103,90,120]),([110,107,80],50,[1,1000,100000]),([15000,14999,4],7,[107,100,200])]:show(*g)
