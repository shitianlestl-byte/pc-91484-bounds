from complexes import *
from general import randomgeom
def angles(w,mass):
    l=w**3*np.array(mass);s=l.sum(axis=1)[:,None];y=l/s;e=w/(s**(1/3))
    return np.min([np.max(abs(np.angle(e*np.exp(2j*np.pi*k/3))),axis=1) for k in range(3)],axis=0)*180/np.pi
def run(n,seed):
 rng=random.Random(seed)
 best,low=180,0
 hist={}
 for i in range(n):
    A,B,C0,H=randomgeom(rng)
    if i%2==0:
        A=round(1e8*(rng.random()*2+1));B=round(rng.uniform(.2,1.6)*1e8);C0=round(A+B-2*np.cos(rng.uniform(.001,3.141))*np.sqrt(A*B))
        H=round(min(A,B,C0)*10**rng.uniform(-2,1.7))
    g=([A,B,C0],H,[round(1e5*10**rng.uniform(-3,3)) for j in range(3)])
    w=allpts(*g)
    if len(w)<46:continue
    d=np.sort(angles(w,g[2]))
    key=int(sum(d<60));hist[key]=hist.get(key,0)+1
    if d[7]<best or d[6]>low:
        best=min(best,d[7]);low=max(low,d[6])
        print(i,'best',g,'range',low,best,np.round(d[:10],3),flush=True)
    if key!=7:
        print('failure',g,key,d);break
 print('counts',hist)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
