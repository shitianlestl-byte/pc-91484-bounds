from sector import *
def vals(w,g):
    abc,H,mass=g
    a,b,c=abc
    l=w**3*np.array(mass);s=l.sum(axis=1)[:,None];y=l/s
    U=b*y[:,0]**2+a*y[:,1]**2+(a+b-c)*y[:,0]*y[:,1]+H
    e=w/(w[:,2]*np.sqrt(U))[:,None]
    su=e @ np.array(mass)
    sw=e**3 @ np.array(mass)
    et=e/(sw**(1/3))[:,None]
    return e,y, su,sw,et
def theta(e):
    return np.max(abs(np.angle(e)),axis=1)*180/np.pi
def counts(w,g):
    e,y,su,sw,et=vals(w,g)
    z0=w/np.roll(w,1,axis=1)
    deg=np.angle(su)
    deg[deg>np.pi/2]-=np.pi;deg[deg<-np.pi/2]+=np.pi
    cands=[et,e,e/su[:,None],e/np.sqrt(su[:,None]**2)**(1/3),e*np.exp(-.33333333333j*deg)[:,None],e*np.exp(-.5j*deg)[:,None],e*np.exp(-.66666666666j*deg)[:,None],z0]
    ds=[np.minimum(theta(z),theta(-z)) for z in cands]
    ds[0]=angles(w,g[2])
    ds[-1]=theta(z0)
    return np.sort(ds,axis=1)
if __name__=='__main__':
 for g in [([20,21,22],2,[22,21,20]),([1000,501,110],39,[234,211,190]),([110,107,80],50,[1,1000,100000]),([15000,14999,4],7,[107,100,200]),([26,26,100],36,[10000,10001,24]),([144520902,7631,142436909],11215,[170000,144955249000,1112682])]:
    w=allpts(*g)
    print(g,'thresholds')
    print(counts(w,g)[:,[6,7]].round(2))
