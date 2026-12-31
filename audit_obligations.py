"""Counterexample queries. No approximation or external data. Run with z3-solver."""
import z3 as z
from pathlib import Path
import sys
count=0
def check(name,facts,goal,logic='QF_NRA'):
    global count
    sol=z.SolverFor(logic)
    sol.set(timeout=25000)
    sol.add(*facts)
    sol.add(z.Not(goal))
    if '--save' in sys.argv:
        out=Path(__file__).resolve().parent/'smt'
        out.mkdir(exist_ok=True)
        (out/(name+'.smt2')).write_text('(set-logic '+logic+')\n'+sol.sexpr()+'\n(check-sat)\n',encoding='ascii')
    result=sol.check()
    if result!=z.unsat:
        raise ValueError((name,result,sol.model() if result==z.sat else sol.reason_unknown()))
    print('unsat',name,flush=True)
    count+=1

def geometry():
    s,a,b,h,x,y,m,u,v=z.Reals('s a b h x y m u v')
    # c=1. x,y denote squared distances. v may also denote the variance.
    check('large_core',[v>=0,4*v<=1,3*v>=h+v],2*h<=1)
    check('small_weight',[s>0,s<=1,b>0,6*b<=1,32*s*(1-s)+8*(1-s)**2*b>=7],5*s>1)
    check('large_weight',[2*s>=1,s<1,x<=1,y>=0,16*h>=7,m>=0,
             m*m*s*s*(h+y)**3<=(1-s)**2*(h+x)**3],m<8)
    check('near_x',[u>=0,6*u*u<=1,s>0,2*s<1,x<=(s+(1-s)*u)**2],2*x<1)
    check('far_y',[s>0,2*s<1,6*b<=a,a+b>=1,a<=1,y>=(1-s)**2*(a-b/4)],5*y>1)
    check('ratio',[16*h>=7,2*x<1,5*y>1],2*(h+x)<3*(h+y))
    check('middle_weight',[5*s>1,s<1,2*u<3,u>0,m>=0,
                           m*m*s*s<=(1-s)**2*u**3],m<8)
    check('crossing',[v>0,v<1,u>0,s*u==3*v*(1-v)*x,u==v*x+y],
          -(1-v)*u+s*u+3*y*(1-v)==2*(1-v)*u)
    # Nonnegative x^2 or x^3 powers are built into QF_NRA, including exact rationals.
    check('N1_cover',[b>0,a>=b,a<=6*b,x>=a,x<=a+b,5*(x-a)>=a-b,
                     v==(a-b)/5,s==x-a-v,u==b-v-s],
                     z.And(u>=0,v>=0,s>=0,b==u+v+s,a==b+5*v,x==b+6*v+s))
    check('N2_cover',[b>0,a>=b,a<=6*b,x>=a,x<=a+b,5*(x-a)<=a-b,
                     v==x-a,s==(a-b)/5-v,u==b-v-s],
                     z.And(u>=0,v>=0,s>=0,b==u+v+s,a==b+5*(v+s),x==b+6*v+5*s))
def implications():
    a,b,c,d,r=z.Reals('a b c d r')
    f,g=a+b*r,c+d*r
    det=a*d-c*b
    # sign for an intercept or slope, sign of determinant, forbidden sign
    for name,terms,ds,fs in [
        ('12_14',[-a,c],1,1),('14_16',[a,-c],1,-1),
        ('20_22',[a,-c],1,-1),('22_24',[-a,c],1,1),
        ('27_28',[-b,d],-1,1),('8_9',[a,-c],-1,1),
        ('9_14',[-a,c],1,1),('9_11',[-a,c],1,1),('11_13',[-b,d],1,-1)]:
        check('pair_'+name,[r>0,ds*det>0]+[t>0 for t in terms],
              z.Not(z.And(fs*f>0,fs*g>0)))
    check('high9',[a<0,a+64*b<0,r>0,r<64],f<0)
    k,l,m,p,q=z.Reals('k l m p q')
    Q=lambda w:l+m*w+k*w*w
    check('linear_roots',[b>0,d<0,b*p==-a,d*q==-c,f>0,g>0],z.And(r>p,r<q))
    check('endpoint',[b!=0,b*p==-a,l*b*b-m*a*b+k*a*a<0],Q(p)<0)
    check('quadratic',[k>0,p<r,r<q,Q(p)<0,Q(q)<0],Q(r)<0)
def signs():
    # Booleans denote positive c, not d. Use all 35 actual powers.
    I=sorted(set(range(37))-{1,35})
    c={i:z.Bool('c%d'%i) for i in I}
    d={i:c[i] if i%2==0 else z.Not(c[i]) for i in I}
    facts=[c[i] for i in [0,4,5,10,26,31,32,36]]
    facts+=[z.Not(c[i]) for i in [2,3,7,29,33,34]]
    facts+=[z.Not(z.And(d[i],d[j])) for i,j in [(12,14),(22,24),(27,28)]]
    facts+=[z.Or(d[14],d[16]),z.Or(d[20],d[22]),z.Not(z.And(d[16],d[18],d[20]))]
    ch=[z.Xor(c[i],c[j]) for i,j in zip(I,I[1:])]
    for typ,extra in [('N',[z.Not(z.And(d[8],d[9]))]),
                     ('O',[z.Not(z.And(d[9],d[14])),z.Not(z.And(d[9],d[11])),z.Or(d[11],d[13])])]:
        check('variation_'+typ,facts+extra,z.Sum([z.If(w,1,0) for w in ch])<=18,'QF_LIA')

def new_region():
    # Normalized triangle, ratio window and closed mass boxes.
    a,b,x,y,g=z.Reals('a b x y g')
    i=(101-b)/4-(a-150)/2
    j=(101-b)/4+(a-150)/2
    k=(b-99)/2
    check('barycentric_shape',[],z.And(b>=99,b+2*z.If(a>=150,a-150,150-a)<=101)==
          z.And(i>=0,j>=0,k>=0,i+j+k==1,149*i+151*j+150*k==a,99*i+99*j+101*k==b),'QF_LRA')
    check('step_real',[],z.And(z.Implies(z.And(a>0,b-a>=0),b>0),
                               z.Implies(z.And(a<0,b-a<=0),b<0)),'QF_LRA')
    check('shape',[a>=149,a<=151,b>=99,b<=101],(a-b-10)**2<40*b)
    check('window',[g>2,x>0,y>0,x<=y+g-2,y<=x+g-2,x>=1,y>=1],
          z.And(g*x>=x+y,g*y>=x+y))
    m,n,r,u,v,w,s,t,h=z.Reals('m n r u v w s t h')
    check('ratio_product',[m>0,n>0,r>0,x*(m+n)==m,y*(n+r)==n,g*(r+m)==r],
          x*y*g==(1-x)*(1-y)*(1-g))
    check('box_lower',[u>=0,v>=0,w>=0,u<=x,v<=y,w<=g,x<=1,y<=1,g<=1,
                       x*y*g==(1-x)*(1-y)*(1-g)],u*v*w<=(1-u)*(1-v)*(1-w))
    check('box_upper',[s<=1,t<=1,h<=1,s>=x,t>=y,h>=g,x>=0,y>=0,g>=0,
                       x*y*g==(1-x)*(1-y)*(1-g)],s*t*h>=(1-s)*(1-t)*(1-h))
    # The C# verifier uses signed high limbs and two nonnegative low limbs.
    D=1<<60
    l,m,h,r,t,u=z.Ints('lo mid hi lo2 mid2 hi2')
    dom=[l>=0,l<D,m>=0,m<D,r>=0,r<D,t>=0,t<D,h>=-D//2,h<D//2,u>=-D//2,u<D//2]
    X=l+D*m+D*D*h
    Y=r+D*t+D*D*u
    H=h+u
    M=m+t+(H%2)*D
    L=l+r+(M%2)*D
    M2=M+2*(L/(2*D))
    avg=(L/2)%D + D*((M2/2)%D) + D*D*(H/2+M2/(2*D))
    check('limb_mean',dom,avg==(X+Y)/2,'QF_LIA')
    check('limb_range',dom,z.And(*(z.And(-8*D<=j,j<8*D) for j in (L,M,H,M2))),'QF_LIA')
    L=l-r
    M=m-t+L/D
    sub=L%D+D*(M%D)+D*D*(h-u+M/D)
    check('limb_difference',dom,sub==X-Y,'QF_LIA')
    e=z.Int('err')
    pos=z.Or(h>0,z.And(h==0,z.Or(m!=0,l>e)))
    neg=z.Or(h< -1,z.And(h== -1,z.Or(m!=D-1,l<D-e)))
    check('limb_signs',dom+[e>=0,e<D],z.And(pos==(X>e),neg==(X< -e)),'QF_LIA')
    # The dyadic midpoint loses less than one additional unit to rounding.
    m,r=z.Reals('m1 m2')
    check('mean_error',[s>=0,x-m<=s,m-x<=s,y-r<=s,r-y<=s,
                        2*a<=m+r,m+r<2*a+2],
          z.And(2*a-x-y<=2*s+2,x+y-2*a<=2*s+2),'QF_LRA')

def counts():
    n,t,b,r,e,i,j=z.Ints('n t b r e i j')
    # t is the number of cut points at the target, b their total orders.
    for limit in [18,16,14,12,10,8]:
        facts=[r<=limit,b>=t,2*n<=2+2*(r-b)-2]
        check('critical_'+str(limit),facts+[b>t],n+t<=limit-1,'QF_LIA')
        check('regular_'+str(limit),facts+[t==0,n==2*e+1],n<=limit-1,'QF_LIA')
        check('average_'+str(limit),[2*(n+t)<=i+j,i<=limit-1,j<=limit-1],n+t<=limit-1,'QF_LIA')
if __name__=='__main__':
    print('Z3',z.get_version_string())
    geometry()
    implications()
    signs()
    counts()
    new_region()
    print('Proved by unsatisfiability:',count)
