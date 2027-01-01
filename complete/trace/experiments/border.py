import numpy as np
def calc(a,b,r,d,ret=False):
    A=1/np.tan(a);B=1/np.tan(b)
    D=(A+B)/(1+r)
    e=(r*d+B)/(r+1);f=(r*d-A)/(r+1)
    p=2*(a+b)/3;z=2*(np.pi-a)/3
    C=(e+f)**2-2*D/np.tan(p)
    g=e*f*((e+f)**2+4)
    disc=C*C-4*g
    out=[]
    for sign in (1,-1):
        v=(-C+sign*np.sqrt(np.maximum(disc,0)))/2
        t=v+e*f
        zz=2*e*np.cos(z)+(e*e+t)*np.sin(z)
        yy=(e*e+t)*np.cos(z)-2*e*np.sin(z)
        t1=2*d*yy/zz-d*d
        ok=(disc>=0)&(v>0)&(1+t>0)&(d*zz>0)
        h=t+1-r**2/(2*r+1)*(t1-t)
        gap=np.where(ok,(t1-t)/(1+d*d+abs(t)),-1000)
        if ret:print('ef',e,f,'zt',zz,t,'disc v',disc,v,'angles',np.angle(e*e+t+2j*e),np.angle(f*f+t+2j*f),'gap',gap,t1,h)
        out.append((gap,ok&(h>0)&(t1>t)))
    return out
def scan(n=100000,rounds=25):
    rng=np.random.default_rng(313)
    best=-1000.
    for i in range(rounds):
        a=rng.uniform(.001,np.pi-.002,n)
        b=(np.pi-a)*rng.uniform(.001,.999,n)
        r=np.exp(rng.uniform(-7,5,n))
        d=np.tan(rng.uniform(-1.56,1.56,n))
        for gap,ok in calc(a,b,r,d):
            j=int(np.argmax(gap))
            if gap[j]>best:
                best=gap[j];print('best',best,'nvalid',sum(gap>-1000),a[j],b[j],r[j],d[j],flush=True)
            if any(ok):
                j=np.where(ok)[0][0]
                print('FOUND',a[j],b[j],r[j],d[j])
                calc(a[j],b[j],r[j],d[j],True);return
if __name__=='__main__':scan()
