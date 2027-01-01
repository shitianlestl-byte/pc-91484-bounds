from sec2 import *
def moments(w,g):
    l=w**3*np.array(g[2]);sl=l.sum(axis=1)[:,None]; y=l/sl
    e=w/sl**(1/3)
    vals=[angles(w,g[2]), theta(w/np.roll(w,1,axis=1))]
    for p in [1,2,3,4,5]:
        for m in [1,p/3,0]:
            zz=w/((w**p@(np.array(g[2],float)**m))[:,None]**(1/p))
            vals.append(np.min([theta(zz*np.exp(k*np.pi*2j/p)) for k in range(p)],axis=0))
    a,b,c,d,e=globals()['vals'](w,g)
    ang=np.angle(c);ang[ang>np.pi/2]-=np.pi;ang[ang<-np.pi/2]+=np.pi
    for p in [0,1/3,1/2,2/3,1]:
        f=a*np.exp(-1j*ang[:,None]*p)
        vals.append(np.minimum(theta(f),theta(-f)))
    return np.sort(vals,axis=1)[:,[6,7]]
def scan(n=500,seed=5):
 rng=random.Random(seed)
 A0=[]
 for i in range(n):
    A,B,C0,H=randomgeom(rng)
    if i%2==0:
        A=round(1e8*10**rng.uniform(-1,3));B=round(1e8);C0=round(A+B-2*np.cos(rng.uniform(.0001,3.141))*np.sqrt(A*B))
        H=round(min(A,B,C0)*10**rng.uniform(-2,2.2))
    g=([A,B,C0],H,[round(1e5*10**rng.uniform(-4,4)) for j in range(3)])
    w=allpts(*g)
    if len(w)!=46:continue
    A0.append(moments(w,g))
    if i%500==0:
        x=np.array(A0)
        print(i,'stats',np.stack((np.max(x[:,:,0],axis=0),np.min(x[:,:,1],axis=0)),axis=1).round(3),flush=True)
 x=np.array(A0)
 print(len(x),'stats',np.stack((np.max(x[:,:,0],axis=0),np.min(x[:,:,1],axis=0)),axis=1).round(3),flush=True)
if __name__=='__main__':scan(2400)
