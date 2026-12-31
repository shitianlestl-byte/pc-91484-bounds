"""PC-91484. Deterministic integer proof of the scalene bound using three projections.
This program and independent.py need only the Python standard library.
"""
from independent import Poly,A,B,C,H,X,ex,rebuild
from math import comb, lcm
from itertools import product
from collections import defaultdict
from functools import cache
from pathlib import Path

MAX_LEVEL,MAX_Q,MAX_DIFF=25,12,5
N=36
@cache
def weights(n):
    L=lcm(*(comb(n,i) for i in range(n+1)))
    return [L//comb(n,i) for i in range(n+1)]

def restriction(n,i,j,left,right):
    # Transform x^i*(1-x)^(n-i) under the homogeneous 2 by 2 matrix.
    x,y=left
    u,v=right
    return sum(comb(i,k)*comb(n-i,j-k)*x**(i-k)*u**k*y**(n-i-j+k)*v**(j-k)
               for k in range(max(0,i+j-n),min(j,i)+1))

def halves(row):
    # A simultaneous dyadic subdivision. Both halves scaled by 2^degree.
    l,r=[],[]
    while row:
        l.append(row[0]<<(len(row)-1))
        r.append(row[-1]<<(len(row)-1))
        row=[a+b for a,b in zip(row,row[1:])]
    return l,r[::-1]

class Pack:
    """Exact parallel integer arithmetic. One digit per control coefficient."""
    def __init__(self,bound,rows=9):
        bits=bound.bit_length()+8*MAX_LEVEL+N*MAX_Q+MAX_DIFF+3
        self.bytes=(bits+7)//8
        self.bits=8*self.bytes
        self.mid=1<<(self.bits-1)
        self.mask=(self.mid*sum(1<<(self.bits*i) for i in range(rows)))
        self.unit=self.mask//self.mid
        self.less=self.mask-self.unit
        self.bias=self.mid*sum(1<<(self.bits*i) for i in range(N+1))
    def encode(self,M):
        return [[sum(x<<(self.bits*i) for i,x in enumerate(v)) for v in row] for row in M]
    def turn(self,mesh):
        # From a list of parameter grids of packed q values to 37 packed grids.
        n=self.bytes
        v=[(self.bias+x).to_bytes((N+1)*n,'little') for m in mesh for r in m for x in r]
        return [int.from_bytes(b''.join(x[i*n:(i+1)*n] for x in v),'little')-self.mask
                for i in range(N+1)]
    def sign(self,x):
        if ((self.less+x)&self.mask)==self.mask:return 1
        if ((self.less-x)&self.mask)==self.mask:return -1
        return 0

def var(S,lo=0,hi=N,j=0):
    """Upper bound on changes after zeros are deleted. Code 0 means unknown."""
    total=0
    a=lo
    for b in range(lo+1,hi+1):
        if b<hi and not S[j][b]: continue
        width=b-a
        if width>1 and j+1<len(S):
            width=min(width,1+var(S,a,b-1,j+1))
        x,y=S[j][a],S[j][b]
        if x and y and width%2!=int(x!=y): width-=1
        total+=width
        a=b
    return total

def compatible(rows,D):
    tables=[defaultdict(list) for _ in range(3)]
    for tab,grid in zip(tables,rows):
        for x,h in grid:tab[h].append(x)
    for h in tables[0]:
        for i,j,k in product(*(t[h] for t in tables)):
            if (i*j*k<=(D-i)*(D-j)*(D-k) and
                (i+1)*(j+1)*(k+1)>=(D-1-i)*(D-1-j)*(D-1-k)):
                yield i,j,k,h

def upper(row,pack,limit,depth=0):
    d=row
    S=[]
    for j in range(MAX_DIFF+1):
        S.append([pack.sign(x) for x in d])
        if 0 not in S[-1]: break
        d=[y-x for x,y in zip(d,d[1:])]
    bound=var(S)
    if bound<=1 or depth>=MAX_Q or limit<=0:return bound
    left,right=halves(row)
    budget=min(limit,bound-1)
    a=upper(left,pack,budget,depth+1)
    if a>budget:return bound
    count=min(bound,a+upper(right,pack,budget-a,depth+1))
    x,y=S[0][0],S[0][-1]
    if x and y and count%2!=int(x!=y):count-=1
    return count

SIDES=(100,103,106)
RADIUS2=11
RANGES=[(910,1100),(900,1070),(950,1100)]   # units of 1/1000
BRACKETS=[(40385,59066),(39372,59946),(40508,60746)] # units of 1/100000

def exterior(axis,sides):
    a,b,c=sides
    h=RADIUS2
    assert 4*a*b>(a+b-c)**2 and c<16*h
    lo,hi=RANGES[axis]
    # edge k=0: ratio at v=1/4 and v=3/4
    assert 1000**2*(9*c+16*h)**3>9*hi**2*(c+16*h)**3
    assert 9*1000**2*(c+16*h)**3<lo**2*(9*c+16*h)**3
    # k=-1/2
    x=Poly({X:2})
    y=2-x
    z=-1
    S=x+y+z
    R=c*y*y+b*z*z+(b+c-a)*y*z+h*S*S
    T=c*x*x+a*z*z+(a+c-b)*x*z+h*S*S
    L=b*x*x+a*y*y+(a+b-c)*x*y+h*S*S
    J=-8*R*T*L+12*h*S*(x*T*L+y*R*L+z*R*T)+9*(4*a*b-(a+b-c)**2)*x*y*z*(x*R+y*T+z*L)
    def controls(poly,n,u,v,d):
        assert max(poly)<=n
        return [sum(t*restriction(n,i,j,(u,d),(v,d)) for i,t in poly.items())
                for j in range(n+1)]
    for i in (0,1):
        w=controls(J,6,i,i+1,2)
        assert w[0]*w[-1]<0 and w[0]*(-1)**i<0
        assert sum(s*t<0 for s,t in zip(w,w[1:]))==1 and all(w)
    for n,sign,ratio in zip(BRACKETS[axis],(1,-1),(hi,lo)):
        w=controls(J,6,n,n+1,100000)
        assert w[0]*sign<0<w[-1]*sign
        B0=1000**2*x*x*R**3-ratio**2*y*y*T**3
        assert min(sign*t for t in controls(B0,8,n,n+1,100000))>0
    print('Axis',axis+1,'exterior degree and edge sign tests passed')

def matrix(blocks,axis):
    sides=SIDES[axis:]+SIDES[:axis]
    exterior(axis,sides)
    a,b,c=sides
    M=[[0]*(N+1) for i in range(9)]
    for (i,j),block in blocks.items():
        z=sum(t*a**ex(e,A)*b**ex(e,B)*c**ex(e,C)*RADIUS2**ex(e,H)
              for e,t in block.items())
        k=3*i+2*j
        for r in range(N+1):
            M[i][r]+=z*weights(8)[i]*weights(N)[r]*restriction(N,k,r,(1,5),(5,1))
    return M

def stress(blocks):
    # Signs at q in 1/1000. At least ten roots in each projection window.
    m=(104,102,100)
    for s,cuts in enumerate(((250,388,500,900,971,986,999,1030,2000,2600,3000),
                             (250,401,500,900,971,986,999,1030,2000,2500,3000),
                             (250,390,500,960,1000,1026,1050,1150,2000,2530,3000))):
        a,b,c=SIDES[s:]+SIDES[:s]
        coeff=[0]*(N+1)
        for (i,j),block in blocks.items():
            z=sum(t*a**ex(e,A)*b**ex(e,B)*c**ex(e,C)*RADIUS2**ex(e,H)
                  for e,t in block.items())
            coeff[3*i+2*j]+=z*m[s]**i*m[(s+1)%3]**(8-i)
        for j,q in enumerate(cuts):
            assert 200<q<5000 and (j==0 or q>cuts[j-1])
            assert (-1)**j*sum(t*q**i*1000**(36-i) for i,t in enumerate(coeff))>0
    print('Stress example: at least 10 projected roots in each window')
    m,n=103638320518,100000000000
    a,b,c=SIDES
    coeff=[0]*(N+1)
    for (i,j),block in blocks.items():
        z=sum(t*a**ex(e,A)*b**ex(e,B)*c**ex(e,C)*RADIUS2**ex(e,H)
              for e,t in block.items())
        coeff[3*i+2*j]+=z*m**i*n**(8-i)
    cuts=(250000,387000,500000,900000,960000,982000,982370,982460,
          984000,987000,1000000,2600000,3000000)
    for j,q in enumerate(cuts):
        assert 200000<q<5000000 and (j==0 or q>cuts[j-1])
        assert (-1)**j*sum(t*q**i*1000000**(36-i) for i,t in enumerate(coeff))>0
    print('Narrow interval example: at least 12 projected roots on axis 1')

def run():
    blocks=rebuild()
    stress(blocks)
    src=[matrix(blocks,i) for i in range(3)]
    pack=Pack(max(abs(w) for M in src for v in M for w in v))
    grids=[{(0,0):pack.encode([[v] for v in M])} for M in src]
    count=0
    rows=[]
    for dep in range(1,MAX_LEVEL+1):
        nxt=[{}, {}, {}]
        D=1<<dep
        accepted=[0,0]
        cleared=[[],[],[]]
        for t,grid in enumerate(grids):
            l,r=RANGES[t]
            for (x,h),mat in grid.items():
                for i,columns in enumerate(zip(*(halves(row) for row in zip(*mat)))):
                    v=list(zip(*columns))
                    z=2*x+i
                    wide=z*(1000+l)>=D*l and (z+1)*(1000+r)<=D*r
                    bound=10 if wide else 8
                    count+=1
                    cap=upper(pack.turn([v]),pack,bound)
                    if cap>bound:nxt[t][z,h]=v
                    else:
                        accepted[int(cap>8)]+=1
                        cleared[t].append(z)
        rows.append('  ('+', '.join(str(sorted(w)) for w in cleared)+')')
        active=list(compatible(nxt,D))
        print('depth',dep,'total',count,'accepted (8,10)',accepted,'left',list(map(len,nxt)),
              'compatible',len(active),flush=True)
        if not active:
            table='[\n'+',\n'.join(rows)+'\n]'
            assert ('def cleared : List Row := '+table+'\n') in Path(__file__).with_name('Cover.lean').read_text(encoding='utf-8')
            print('COVERED. All positive mass triples.',count,'tests.')
            return
        grids=[{(v[i],v[3]):nxt[i][v[i],v[3]] for v in active} for i in range(3)]
    raise ArithmeticError('cover incomplete')

if __name__=='__main__':run()
