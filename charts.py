"""Integer checks on dehomogenized charts. Only Python's standard library."""
from independent import Poly, poly, ex, X,Y,Z,A,B,C,H, rebuild
from functools import lru_cache

v,w,t=[Poly({i:1}) for i in (X,Y,Z)]
N=(2+v,2+v+w,2+2*v+w)
O=(1+w,(1+v)**2*(1+w),(1+(1+v)**2)*(1+w)+2*(1+v)*w)
s=1+v+w
charts=[
    ("N",N,t,2+2*t,34,69026),
    ("O",O,t,2+2*t,39,266333),
    ("N-low",N,7*t,16+16*t,1,4557),
    ("N-1",(s,s+5*v,s+6*v+w),t,2+2*t,1,4620),
    ("N-2",(s,s+5*(v+w),s+6*v+5*w),t,2+2*t,1,4620),
    ("N-high",(1+v,6*(1+v)+w,6*(1+v)+v+w),7+8*t,16+16*t,1,715),
]
def multiply(p,q):
    # Mixed-radix evaluation. A bound on the l1 norm precludes digit carries.
    if len(p)*len(q)<15000: return p*q
    lo=lambda d,h:max(ex(i,h) for i in d)
    m,n,l=[lo(p,h)+lo(q,h)+1 for h in (X,Y,Z)]
    assert max(m,n,l)<=256
    cap=sum(map(abs,p.values()))*sum(map(abs,q.values()))
    width=(cap.bit_length()+1+7)//8
    size=m*n*l
    def pack(d):
        pos,neg=bytearray(size*width),bytearray(size*width)
        for i,x in d.items():
            j=width*(ex(i,X)+m*(ex(i,Y)+n*ex(i,Z)))
            (pos if x>0 else neg)[j:j+width]=abs(x).to_bytes(width,'little')
        return int.from_bytes(pos,'little')-int.from_bytes(neg,'little')
    off=1<<(8*width-1)
    bias=int.from_bytes(off.to_bytes(width,'little')*size,'little')
    data=(pack(p)*pack(q)+bias).to_bytes(size*width,'little')
    d=Poly()
    for i in range(size):
        a=int.from_bytes(data[i*width:(i+1)*width],'little')-off
        if a: d[(i%m)*X+((i//m)%n)*Y+(i//(m*n))*Z]=a
    return d

def substitute(blocks,geo,num,den,keys):
    b,a,c=geo
    @lru_cache(None)
    def geom(i,j):
        return a**i*b**j*c**(10-i-j)
    time=[den**(10-l)*num**l for l in range(11)]
    rows={}
    for (i,j),p in sorted(blocks.items()):
        k=3*i+2*j
        if k not in keys: continue
        slices=[Poly() for _ in range(11)]
        for e,x in p.items():
            slices[ex(e,H)]+=geom(ex(e,A),ex(e,B))*x
        block=sum((p*t for p,t in zip(slices,time)),Poly())
        rows.setdefault(k,[]).append((-1)**k*block)
    return rows

def tests(blocks):
    total=count=0
    for name,geo,num,den,nt,ns in charts:
        short=name not in ("N","O")
        row=substitute(blocks,geo,num,den,[8,9] if short else range(37))
        def det(i,j):
            a,b=row[i]
            c,d=row[j]
            return multiply(a,d)-multiply(b,c)
        out=[]
        def check(p,sign=1):
            assert p and all(t*sign>0 for t in p.values()),(name,len(out))
            out.append(len(p))
        if short:
            if name=="N-high":
                a,b=row[9]
                check(a+64*b,-1)
            else: check(det(8,9),-1)
        else:
            for k in (0,2,3,4,5,7,10,26,29,31,32,33,34,36):
                for p in row[k]:
                    check(p,(-1)**k*(-1 if k in (2,3,7,29,33,34) else 1))
            for k in (9,12,16,22): check(row[k][0],-1)
            for k in (14,20,24): check(row[k][0])
            for k in (16,28): check(row[k][1])
            for k in (20,27): check(row[k][1],-1)
            for i,j in ((12,14),(14,16),(20,22),(22,24)): check(det(i,j))
            check(det(27,28),-1)
            l,m,k=row[18]
            check(k)
            for i in (16,20):
                a,b=row[i]
                check(multiply(multiply(m,a)-multiply(l,b),b)-multiply(k,multiply(a,a)))
            if name=='O':
                check(row[11][0])
                check(row[11][1],-1)
                check(row[13][1])
                for i,j in ((9,14),(9,11),(11,13)): check(det(i,j))
            else: check(row[8][0])
        print(name,len(out),sum(out),flush=True)
        assert (len(out),sum(out))==(nt,ns)
        total+=sum(out)
        count+=len(out)
    print("Verified %d tests on %d nonzero coefficients"%(count,total))
if __name__=="__main__": tests(rebuild())
