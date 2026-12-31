"""Two ordered extrema for an explicit subregion of band E. Integer arithmetic."""
from project import A,S,Y,L,H,J,C,D0,R,W

p=(D0**2+S)*(R**3+12*R*S)-2*D0*S*(6*R*R+8*S)
q=2*D0*(R**3+12*R*S)-(D0**2+S)*(6*R*R+8*S)
Z=S*q**2*(53**2+50**2)**2-p**2*(53**2-50**2)**2
T=J.derivative(0)*C.derivative(1)-J.derivative(1)*C.derivative(0)

# s0,y0, four slopes, row reduction matrix, sign of T, sign of Z.
rows=[
 (56207,229664,19,-648,-3,-429,166943,-8494,133138,4457,1,-1),
 (77896,271855,-16,-13,-73,907,-44577,-6054,-220068,4819,-1,1),
 (18606,405815,40,35,-351,379,-8277,5030,-157878,-21241,1,1),
 (7174,477578,-77,164,391,-740,-45009,-996,157431,12799,-1,1)]

def positive(f):
    v=f.to_dict()
    centre=v.pop((0,0,0,0),0)
    assert centre>sum(abs(a) for a in v.values())

def checkrow(row,radius,dl,dh):
    s0,y0,a,b,c,d,a0,b0,c0,d0,sg,level=row
    assert a0*d0!=b0*c0
    m=10**6
    args=(s0+radius*S+a*dl*L+b*dh*H,y0+radius*Y+c*dl*L+d*dh*H,
          2900000+1000*dl*L,1120000+1000*dh*H)
    def apply(f):
        w=int(f.total_degree())
        return A.from_dict({e:v*m**int(w-sum(e)) for e,v in f.to_dict().items()}).compose(*args)
    for i,f in enumerate((a0*J+b0*C,c0*J+d0*C)):
        g=apply(f)
        for v in (-1,1):positive(g.subs({i:v})*v)
    for f in (sg*T,q,level*Z,S,Y,W,D0):positive(apply(f))
    print('Box',s0,y0,'four faces and seven interior signs passed')

def main():
    u=R.compose(S*S,Y,L,H)
    F=p.compose(S*S,Y,L,H)+S*q.compose(S*S,Y,L,H)
    assert (D0+S)**2*(u-2*S)**3==F
    # Bounds for the vertical quartic, multiplied by 10^6.
    l0,l1,h0,h1=2820,2980,1115,1125
    w=[2*(l0+h0)*(h0+1000),2*h0*(4*h0+5000-l1),
       -4*l1*l1-8*l1*h1+12*h0*h0+8000*h0,2*h0*(4*h0-l1),2*h0*(l0+h0)]
    assert 4*h0>l1
    for _ in range(150):w=[a+b for a,b in zip([0]+w,w+[0])]
    assert min(w)>0
    print('Vertical quartic: all',len(w),'lower coefficients positive after multiplication')
    for row in rows[:2]:checkrow(row,2500,80,5)
    for row in rows[2:]:checkrow(row,10,0,0)
    # Distinct boxes at the center, including the two extra witnesses.
    radii=[2500,2500,10,10]
    for i in range(4):
        for j in range(i):
            assert abs(rows[i][1]-rows[j][1])>radii[i]+radii[j]
    print('At L=2.9, H=1.12 there are at least four physical stationary points')
if __name__=='__main__':main()
