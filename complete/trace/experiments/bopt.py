from border import *
from scipy.optimize import differential_evolution as de
def get(a,b,r,d,sign=1):
    A=1/np.tan(a);B=1/np.tan(b)
    D=(A+B)/(1+r)
    e=(r*d+B)/(r+1);f=(r*d-A)/(r+1)
    p=2*(a+b)/3;z=2*(np.pi-a)/3
    C=(e+f)**2-2*D/np.tan(p)
    g=e*f*((e+f)**2+4)
    disc=C*C-4*g
    v=(-C+sign*np.sqrt(np.maximum(disc,0)))/2
    if sign==1:v=np.where(C>0,-2*g/(np.sqrt(np.maximum(disc,0))+C),v)
    t=v+e*f
    zz=2*e*np.cos(z)+(e*e+t)*np.sin(z)
    yy=(e*e+t)*np.cos(z)-2*e*np.sin(z)
    t1=2*d*yy/zz-d*d
    ok=(disc>=0)&(v>0)&(1+t>0)&(d*zz>0)
    h=t+1-r**2/(2*r+1)*(t1-t)
    l2=(t1-t)/(2*r+1)
    R=np.array([d*d+t1-2j*d,e*e+t-2j*e,f*f+t-2j*f])
    lam=np.array([-r+0j,(A+1j)/D,(B-1j)/D])
    m=abs(lam)*abs(R)**1.5
    abc=np.array([(e-f)**2,(d-f)**2+l2,(d-e)**2+l2])
    return ok&(h>0)&(t1>t),h,abc,m,(a,b,r,d,e,f,l2,t,t1)
def scan(n=100000,rounds=40):
    rng=np.random.default_rng(313)
    values=[]
    for i in range(rounds):
        a=rng.uniform(.00001,np.pi-.00002,n)
        b=(np.pi-a)*rng.uniform(.00001,.99999,n)
        r=np.exp(rng.uniform(-10,6,n))
        d=np.tan(rng.uniform(-1.568,1.568,n))
        for sign in (1,-1):
            ok,h,abc,m,x=get(a,b,r,d,sign)
            if ok.any():values.append(np.array([np.full_like(a,sign),h,*abc,*m,*x])[:,ok])
    v=np.hstack(values)
    np.save('bopt.npy',v)
    s,h,a,b,c,p,q,r,*x=v
    print(v.shape,(s<0).sum())
    for w in [*x,h/np.minimum.reduce([a,b,c]),a/b,a/c,b/c,p/q,p/r,q/r,(a-b-c)/np.sqrt(b*c)]:
        print('minmax',w.min(),w.max(),np.quantile(w,[.1,.5,.9]))
    k=h/np.minimum.reduce([a,b,c])
    print(v[:,np.argmin(k)])
if __name__=='__main__':scan()
