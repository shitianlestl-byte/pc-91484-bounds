from complexes import allpts
from pathlib import Path
import mpmath as mp
mp.mp.dps=100
mass=(22,21,20)
def polynomial(t1,t2,t3):
    u,v,w=[m*t**3 for m,t in zip(mass,(t1,t2,t3))]
    a=2+22*v*v+21*w*w+23*v*w
    b=2+22*u*u+20*w*w+21*u*w
    c=2+21*u*u+20*v*v+19*u*v
    return u+v+w-1,t1*t1*a-t3*t3*c,t2*t2*b-t3*t3*c
sol=allpts((20,21,22),2,mass)
assert len(sol)==46
D=10**24
boxes=[]
for v in sol:
    w=list(map(mp.mpc,map(complex,v)))
    S=sum(m*t**3 for m,t in zip(mass,w))
    s=[a/S**(mp.mpf(1)/3) for a in w]
    z=mp.findroot(polynomial,s,tol=mp.mpf('1e-80'))
    assert max(map(abs,polynomial(*z)))<mp.mpf('1e-79')
    for k in range(3):
        y=[t*mp.expj(2*mp.pi*k/3) for t in z]
        flat=tuple(int(mp.nint(r*D)) for a in y for r in (a.real,a.imag))
        boxes.append(flat)
boxes.sort(key=lambda a:(not all(a[i]>0 and a[i+1]==0 for i in (0,2,4)),a))
assert len(set(boxes))==138
path=Path('candidate-centers.txt')
path.write_text(''.join(' '.join(map(str,t))+'\n' for t in boxes),encoding='ascii')
print('count',len(boxes),'minsep',min(max(abs(e-f) for e,f in zip(a,b)) for a in boxes for b in boxes if a!=b))
print(*boxes[:7],sep='\n')
