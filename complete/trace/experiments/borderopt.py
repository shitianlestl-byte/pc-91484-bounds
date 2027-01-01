from bopt import *
def op(x,mode=0):
    a,b,r,d=x
    y=get(a,b,np.exp(r),d)
    ok,h,(A,B,C),(p,q,s),t=y
    if not ok:return 1
    return -[ (p+s)/q*A/h, B/h, B/A, p/q, s/q, (p+s)/q,-t[4],t[2],-t[5],t[3],t[7],t[8],(p+s)/q*(A+h)/h, (p+s)/q*(A+2*h)/h ][mode]
if __name__=='__main__':
    import sys
    s,h,a,b,c,p,q,r,al,be,rr,d,e,f,l,t,t1=np.load('bopt.npy')
    allx=np.stack([al,be,np.log(rr),d],axis=1)
    for mode in map(int,sys.argv[1:]):
        obj=lambda x:op(x,mode)
        X=allx[np.argsort(list(map(obj,allx)))[:30]]
        res=de(obj,[(.3,2.2),(.000001,1),(-18,8),(.00001,3)],init=X,popsize=30,maxiter=500,tol=1e-8,polish=False,seed=1)
        print(mode,-res.fun,res.x,flush=True)
