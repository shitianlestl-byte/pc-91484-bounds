from border import *
from sector import *
def rec(a,b,r,d):
    A=1/np.tan(a);B=1/np.tan(b)
    D=(A+B)/(1+r)
    e=(r*d+B)/(r+1);f=(r*d-A)/(r+1)
    p=2*(a+b)/3;z=2*(np.pi-a)/3
    C=(e+f)**2-2*D/np.tan(p)
    g=e*f*((e+f)**2+4)
    disc=C*C-4*g
    v=(-C+np.sqrt(disc))/2
    t=v+e*f
    zz=2*e*np.cos(z)+(e*e+t)*np.sin(z)
    yy=(e*e+t)*np.cos(z)-2*e*np.sin(z)
    t1=2*d*yy/zz-d*d
    h=t+1-r**2/(2*r+1)*(t1-t)
    l2=(t1-t)/(2*r+1)
    R=np.array([d*d+t1-2j*d,e*e+t-2j*e,f*f+t-2j*f])
    lam=np.array([-r,(A+1j)/D,(B-1j)/D])
    m=abs(lam)*abs(R)**1.5
    print('construct',R,lam,np.angle(R)+np.angle(lam)*2/3,m)
    abc=[(e-f)**2,(d-f)**2+l2,(d-e)**2+l2]
    print('shape',abc,h)
    for fac in [.1,.99,1.01,2,10]:
        G=([round(1e9*x) for x in abc],round(h*1e9),[round(1e12*x*(fac if j==0 else 1)) for j,x in enumerate(m)])
        w=allpts(*G)
        D0=np.sort(angles(w,G[2]))
        print(fac,len(w),np.round(D0[:11],5))
if __name__=='__main__':
 rec(1.4694071814834366,0.00825984958696859,0.007900040442638022,0.7750725026042549)
