from complexes import *
from general import randomgeom
def run(n,seed):
 rng=random.Random(seed)
 best=180
 hist={}
 for _ in range(n):
    A,B,C0,H=randomgeom(rng)
    g=([A,B,C0],H,[round(1e4*10**rng.uniform(-1.5,1.5)) for j in range(3)])
    w=allpts(*g)
    if len(w)<46:continue
    angles=np.max(abs(np.angle(w/np.roll(w,1,axis=1))),axis=1)*180/np.pi
    key=int(sum(angles<60));hist[key]=hist.get(key,0)+1
    if sorted(angles)[7]<best:
        best=sorted(angles)[7]
        print('best',g,best,sorted(angles)[:10],flush=True)
    if key>7:
        show(*g); break
 print('counts',hist)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
