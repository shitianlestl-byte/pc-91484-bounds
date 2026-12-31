"""Formal real-arithmetic implications, solved as unsatisfiable counterexample queries."""
import z3 as z
from pathlib import Path
import sys
Q=z.RealVal
a=Q(2)/5
b=Q(3)/5
count=0

def prove(name,hyp,claim):
    global count
    s=z.SolverFor('QF_NRA')
    s.set(timeout=12000)
    s.add(*hyp,z.Not(claim))
    if '--save' in sys.argv:
        d=Path(__file__).resolve().parent/'smt'
        d.mkdir(exist_ok=True)
        (d/(name+'.smt2')).write_text('(set-logic QF_NRA)\n'+s.sexpr()+'\n(check-sat)\n',encoding='ascii')
    t=s.check()
    if t!=z.unsat: raise ArithmeticError((name,t,s.model() if t==z.sat else s.reason_unknown()))
    print('unsat',name,flush=True)
    count+=1

def f(w):return w*(3*w+5)*(w+1)/2
def g(w):return w*(3*w-5)*(w-1)/2
x,y,r,s,u,v,p,A,T,E,Y,H,D,L,K,J,P=z.Reals('x y r s u v p A T E Y H D L K J P')

def identities():
    prove('equilateral_geometry',[x+y+s==1],2*y*y+2*s*s+2*y*s==1-2*x+x*x+y*y+s*s)
    prove('reconstruction',[T>0,T==x+y+s,(1+H)*T*T==2*T-x*x-y*y-s*s],
        T*T*(1+H)-2*T*x+x*x+y*y+s*s==2*T*(1-x))
    prove('log_flow',[0<x,x<1,x!=a,(a-x)*r==x*(1-x)],(2-5*x)*r==5*x*(1-x))
    prove('flow_to_y',[0<x,x<1,x!=a,(a-x)*r==x*(1-x),y*(a-x)==x],
          z.And(r==x+b*y,(a-x)*(a-x)*f(y)==a*r))
    prove('second_moment',[(a-x)*r==x*(1-x)],2*x*r==2*a*r-2*x*(1-x))
    # r=T'/T, s=A', u=E'/E.
    base=[T>0,A>0,A<1, E*(A+a)*b==a*T,r*T==T+b*Y,
          s==(1-2*a-A)*r+2*A,(r-u)*(A+a)==s]
    prove('height_direction',base, T*(s-(1+A)*r)==-2*b*(A+a)*(Y+E))
    prove('stationary_flow',base+[Y+E==0],z.And(r*(A+a)==A,s*(A+a)==A*(1+A),u*(A+a)**2==-b*A))
    prove('slow_E',base+[r>=0],u>=-2)
    prove('delta_bounds',[A>0,A<1,D*(A+a)**2==b*A,K*(a+A)**4==b*(a-A)*A*(1+A)],
          z.And(D>0,D<=Q(3)/8,K<1,K> -1))
    prove('delta_times_E',[A>0,T>0,D*(A+a)**2==b*A,E*(A+a)*b==a*T],
          10*D*E*T*T==9*E*E*(T-b*E))
    prove('height_monotone',[0<x,x<1,0<A,A<1],-2*(A+x)<0)
    prove('E_increases_high',[x>a,A>0],2*A+2*x+a-1>0)
    prove('match_increase',[r>=1,s>r],
          s**3*(1+s)*(1+r+r**2+r**3+r**4)>r**3*(1+r)*(1+s+s**2+s**3+s**4))

def slopes():
    prove('one_small_cap',[r>0,r<=1,u>Q(5)/3,u<=Q(5)/3+Q(11)/20*r*r,E==u-r],
          z.And(E>0,E<=Q(5)/3))
    prove('E_ratio',[T>0,T<=1+a*r,r>0,r<=1,E>=Q(5)/3-r,E<=Q(5)/3,b*E<T],
          z.And(9*E*E<=25*T, (T-b*E)*(1+a*r)<=T*r))
    prove('small_error',[T>0,E>0,9*E*E<=25*T,r>0,(T-b*E)*(1+a*r)<=T*r,
                          10*D*E*T*T==9*E*E*(T-b*E)],
          2*D*E*(1+a*r)<=5*r)
    prove('low_convexity',[p>0,v>0],f(p)+f(v)>=2*f((p+v)/2))
    prove('high_monotonicity',[u>=Q(5)/3,v>=u],g(v)>=g(u))
    prove('slope_identity',[r==u-p], f(p)-g(u)==(8-Q(9)/2*r)*p*u-g(r))
    base=[u>Q(5)/3,p>=v,v>0,0<E,E<=1,0<D,D<=Q(3)/8,r==v+E,u==p+r,r<=Q(16)/9]
    prove('positive_slope_1',base+[r<=Q(4)/3],f(p)+f(v)-g(u)>D*E)
    prove('positive_slope_2',base+[r>=Q(4)/3],f(p)+f(v)-g(u)>D*E)
    prove('nonpositive_forces_small_high',[p>=v,p+v>=1,u-p>Q(16)/9,u>Q(5)/3,(u-1)*x==a*u],
          31*x<24)
    # Set p,v,-u as the three signed y's. Compute the first five power sums.
    w=[Q(3),-E,P,Q(2)/3*(D*E-4*P+Q(5)/2*E)]
    q1=w[1]
    q2=(q1**2-P)/2
    q3=(w[3]-q1**3+3*q1*q2)/3
    for i in [4,5]:w.append(q1*w[i-1]-q2*w[i-2]+q3*w[i-3])
    prove('newton_two',[],2*(p*v-p*u-v*u)==(p+v-u)**2-(p*p+v*v+u*u))
    prove('newton_three',[],p**3+v**3-u**3==(p+v-u)**3-3*(p+v-u)*(p*v-p*u-v*u)-3*p*v*u)
    for n in (4,5):
        prove('newton_'+str(n),[],p**n+v**n+(-u)**n==
             (p+v-u)*(p**(n-1)+v**(n-1)+(-u)**(n-1))-
             (p*v-p*u-v*u)*(p**(n-2)+v**(n-2)+(-u)**(n-2))-
             p*v*u*(p**(n-3)+v**(n-3)+(-u)**(n-3)))
    prove('ffprime',[],4*f(x)*(Q(9)/2*x**2+8*x+Q(5)/2)==27*x**5+120*x**4+188*x**3+120*x**2+25*x)
    B=90*D*E+135*E**3-1080*E**2+2785*E-2288
    C=24*D**2*E+90*D*E**3-640*D*E**2+752*D*E-27*E**5+120*E**4+225*E**3-1600*E**2-24*E*K+1730*E
    prove('curvature_identity',[],6*(27*w[5]+120*w[4]+188*w[3]+120*w[2]+25*w[1])+24*E*(D**2-K)==B*P+C)
    dom=[0<E,E<=1,0<=D,D<=Q(3)/8,K>=-1,K<=1]
    prove('curvature_coefficient',dom,B< -400)
    prove('curvature_constant',dom,C<900)
    prove('curvature_negative',[L< -400,J<900,P>=Q(25)/9],L*P+J<0)

def two_high():
    prove('E_on_nonnegative_levels',[T>0,A>0,T<=1+A,b*E*(A+a)==a*T],E<Q(5)/3)
    prove('E_overall',[T>0,T<3,A>0,b*E*(A+a)==a*T],z.And(0<E,E<5))
    prove('two_high_low_larger',[u>Q(5)/3,v>Q(5)/3,p>=u+v-Q(5)/3],
          z.And(p>u,p>v,4*p>1+p))
    prove('two_high_growth',[u>=Q(5)/3,v>=Q(5)/3,p>=u+v-Q(5)/3],
          f(p)-g(u)-g(v)>20)
    prove('two_high_T',[x>a,y>a,s>Q(1)/4,T==x+y+s,Y>=-Q(5)/3],T+b*Y>0)
def ties():
    prove('tie_low_height',[s>=0,s<=a,T==2*a+s,
          T*(1-A)==2*a*a+s*s,b*E*(A+a)==a*T],
          z.And(E<=Q(4)/5,1+A>=Q(4)/3*T,z.Implies(s<a,1+A>Q(4)/3*T)))
    prove('tie_high_E',[s>a,s<1, T==2*a+s,A>0,b*E*(A+a)==a*T],E<3)
    prove('tie_stationary_slope',[0<E,E<=Q(4)/5,0<D,D<=Q(3)/8,v+E==Q(16)/9],
          f(v)-g(Q(16)/9)-D*E>1)
    X=s**3*(s+1)
    Z=s+1
    B=s**4+s**3+s**2+s+1
    L=(2*s**3+4*s**2+6*s+3)*(3*s**3+6*s**2+4*s+2)
    N=10*(s+1)**2*(s**4+2*s**3+4*s**2+2*s+1)
    prove('tie_pair_cancellation',[],z.And(
          (5*X-2*B)*(2*B-5*Z)==(s-1)**2*L,
          5*X*(2*B-5*Z)-5*Z*(5*X-2*B)==(s-1)**2*N))
    prove('tie_pair_limit',[s==1],z.And(L>0,9*N==16*L))
    prove('branch_scale',[x>0,y>0,x<1,y<1,s>1,x==s**3*y,1-y==s*s*(1-x)],
          z.And(y*(s**4+s**3+s**2+s+1)==s+1, x**2*(1-x)**3==y**2*(1-y)**3))
    prove('general_geometry',[x+y+s==1],(p+r)*y*y+(p+v)*s*s+2*p*y*s==
          p*(1-2*x)+p*x*x+r*y*y+v*s*s)
    prove('compact_window',[r>=1,s<=3,H>=r/10,H<=s/2],z.And(H>=Q(1)/10,H<=Q(3)/2))
def symmetric():
    q,t,k,h,w,a0,X0,z0,M0,N0=z.Reals('q t k h w a0 X0 z0 M0 N0')
    prove('axis_signs',[h>0,w>0,16*h+5<w],-4*w*w-32*w*h+192*h*h+32*h<0)
    prove('reflection_parameter',[q>0,t*q==q*q-q+1],
          z.And(q*(t-1)==(q-1)**2,t>=1,z.Implies(q!=1,t>1)))
    # Three elementary rational identities with t=(q^2-q+1)/q.
    r=q*q-q+1
    prove('reflection_C',[],z.And(r*r*(r+3*q)==(1+q**3)**2,
            r*(r+3*q)==(q+1)*(1+q**3),r+q==q*q+1))
    prove('reflection_factor',[],
          q*q*((1+q**3)*k+1)-q**3*(k*(1+q**3)+q**3)==
          -(q*q-1)*(q*q*(q*q+1)+q*q*r*k))
    prove('reflection_distance',[],(q**3-1)*(q+1)==(q-1)*(r+2*q)*(q+1))
    prove('reflection_Q3',[t>=1,k>=0,a0>0,X0==t*(t+3),z0==t*X0,
          h*(1+k)**2*z0==t*(k+1)+1-a0*z0*k**2],
          z0*(a0+h*(1+k)**2)-1==(1+k)*(t+a0*z0*(1-k)))
    prove('reflection_positive',[t>=1,k>=0,h>0,w>1,X0==t*(t+3),z0==t*X0],
          z.And(z0>=4,w*z0+4*h*z0*(1+k)**2>4))
    prove('reflection_geometry',[p+s==1,w==4*a0-1],z.And(
          (2*s+k)**2+w*k*k==4*(s*s+k*s+a0*k*k),
          (2*p+k)**2+w*k*k==4*(p*p+k*p+a0*k*k),
          (p-s)**2+w==4*(a0-p*s)))
    prove('reflection_cubic',[p>0,s>p,v>0,L<0],L*(p-s)*(p+v)>0)
    prove('reflection_slope',[M0>0,N0>0,t>0,k>0,
          v*t*(t+3)*M0== -4*(1+k)*N0,
          4*(1+k)*N0*x-t*(t+3)*M0*y!=0],y+v*x!=0)
    prove('joint_product',[0<=x,x<=p,0<=y,y<=r,0<=s,s<=v,p<=1,r<=1,v<=1],
          z.And(x*y*s<=p*r*v,(1-p)*(1-r)*(1-v)<=(1-x)*(1-y)*(1-s)))
    prove('joint_window',[r>0,x*(1+r)==r,p>=0],
          z.And((x*(1+p)>=p)==(r>=p),(x*(1+p)<=p)==(r<=p)))
    prove('contour_factor',[x>0,y>0],x*x+x*y+y*y>0)
    prove('edge_variation',[h>0,r>0,4*h<r],6*h*h-2*r*(r+2*h)<0)
if __name__=='__main__':
    print('Z3',z.get_version_string())
    identities()
    slopes()
    two_high()
    ties()
    symmetric()
    print('Passed',count)
