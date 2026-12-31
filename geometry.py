"""Real-algebra checks for the critical curve and the two mass windows."""
from obligations import prove,Q,z
x,y,d,h,l,s,r,b,D,w,n,q,k,u=z.Reals('x y d h l s r b D w n q k u')
inside=[x>0,y>0,x+y<1,l>0,h>0,d==1-y,s==x*x,r==1+s+l*y*y+h,
        D==r*r-4*s,w==d*d-s]
prove('distance_difference',[r==1+x*x+l*y*y+h],r-2*x==(1-x)**2+l*y*y+h)
prove('positive_factors',inside,z.And(w>0,D>0,r>2*x,s>0))
prove('graph_slope',inside+[n==D+6*l*y*w],x*n>0)
prove('three_projections',inside,z.And(y<1,s+y<1,s/2+y<1,y<s+y))
prove('tangent_test',[s==x*x],b*k-x*n*2*x*q==b*k-2*s*n*q)
prove('peak_test',[x>0,b>0,q>0,b>x*q,s==x*x],
      z.And((s*q*q*(53**2+50**2)**2-b*b*(53**2-50**2)**2>0)==
            (50**2*(b+x*q)>53**2*(b-x*q)),
            (s*q*q*(53**2+50**2)**2-b*b*(53**2-50**2)**2<0)==
            (50**2*(b+x*q)<53**2*(b-x*q))))
# On the base the sign of M is a quadratic in s=x^2.
M=(1+s+h)**2-4*s+3*(s-1-h)*(1-s)
prove('base_quadratic',[],M==-2*s*s+(4+5*h)*s+(1+h)*(h-2))
prove('base_increasing',[h>0,s>=0,s<b,b<=1],
      -2*b*b+(4+5*h)*b > -2*s*s+(4+5*h)*s)
prove('base_large',[h>2,0<=s,s<=1],M>0)
prove('side_threshold',[l>0,h>0,2*h>l+1,0<=x,x<=1],
      (h+(1+l)*(1-x)**2)*(h+(1+l)*x*x)>
      3*x*(1-x)*(1+l)*(h+(1+l)*x*(1-x)))
prove('axis_quartic_coefficients',[l>0,h>=l],
      z.And(4*h+5-l>0,4*h-l>=0,-4*l*l-8*l*h+12*h*h+8*h>0))
prove('axis_factor_large',[l>0,h>2,y>=0],l*y*y+3*y+h-2>0)
prove('high_chart',[h>2,l>2*h-1,k*(h-1)==l-(2*h-1)],
      z.And(k>0,3+2*(h-2)+(1+(h-2))*k==l))
prove('basic_range',[l>0,l<=Q(27)/10,h<=Q(1)/10],
      z.And(l+1<4,10*h<l+1))
prove('rescale_radius',[h>0,r>0,4*r*r==h],
      ((h>Q(27)/25) & (h<Q(32)/25))==((100*r*r>27) & (100*r*r<32)))
prove('altitude_transform',[l>=100,r>0,r*r*l==1],r<=Q(1)/10)
prove('last_substitution',[r>0,x>0,3*y*(1+r*x)==2*r*x],z.And(y>0,3*y<2))
prove('tail_separation',[s>0,s+y<1,3*y>=2],z.And(3*(s+y)>2,s+y<1))
prove('two_radii',[l>=Q(27)/10,h>=0,h<=Q(1)/3],z.And(10*h<=l+1,10*h<=4))
t,mu,X,v=z.Reals('t mu X v')
prove('mass_threshold',[t>0,t**3==mu,100*mu>=103],1000*t**2>1019)
prove('right_window',[q>0,x>0,r-2*x>0,q**2*(r-2*x)==r+2*x],q>1)
prove('reflected_window',[t>0,q>0,mu==t**3,X>1,mu*X==q**3],q>t)
prove('reflected_change',[t>0,t**3==mu,q==t*v,mu*X==q**3],
      z.And(X==v**3,q**2==t**2*v**2))
prove('apex_sign',[h>0,D>0],-2*D*h+3*h*D>0)
prove('denominator_leg',[l>0,X>0],(1+l)*X**2+(2*l-2)*X+1+l>0)
import obligations
print('Passed',obligations.count)
