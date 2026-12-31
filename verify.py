"""Exact coefficient certificate for the 17-point bound in general-17.md.

Run python verify.py with python-flint 0.9.0 installed. No input files.
This program checks polynomial statements, not the topological argument.
"""
from functools import lru_cache
from itertools import product
from flint import fmpz_mpoly_ctx

C = fmpz_mpoly_ctx.get(["X","Y","z","a","b","c","H"])
X,Y,z,a,b,c,H = C.gens()
D = fmpz_mpoly_ctx.get(["a","b","c","H"])
E = fmpz_mpoly_ctx.get(["u","v","w","t"])
u,v,w,t = E.gens()


def require(flag, info):
    if not flag:
        raise ArithmeticError(str(info))


def det3(M):
    return sum(M[0][i]*(M[1][(i+1)%3]*M[2][(i+2)%3] -
                         M[1][(i+2)%3]*M[2][(i+1)%3]) for i in range(3))


def sylvester(f, g):
    # Independent of the library resultant. Expand the 8 by 8 determinant
    # along rows, caching minors with the same remaining columns.
    def coeffs(q, degree):
        d = q.to_dict()
        return [C.from_dict({k[:2]+(0,)+k[3:]:value for k,value in d.items()
                             if k[2]==j}) for j in range(degree,-1,-1)]
    A = coeffs(f,2)
    B = coeffs(g,6)
    M = [[0]*i+A+[0]*(5-i) for i in range(6)]
    M += [[0]*i+B+[0]*(1-i) for i in range(2)]
    # Remove the two long rows first.
    M = M[-2:]+M[:-2]
    @lru_cache(None)
    def minor(cols):
        if not cols:
            return 1
        row = M[8-len(cols)]
        return sum((-1)**i * row[j] * minor(cols[:i]+cols[i+1:])
                   for i,j in enumerate(cols) if row[j])
    return minor(tuple(range(8)))


def build():
    S = X+1+z
    R = c+b*z**2+(b+c-a)*z+H*S**2
    T = c*X**2+a*z**2+(a+c-b)*X*z+H*S**2
    U = b*X**2+a+(a+b-c)*X+H*S**2
    area4 = 4*a*b-(a+b-c)**2
    J = -8*R*T*U+12*H*S*(X*T*U+R*U+z*R*T)+9*area4*X*z*(X*R+T+z*U)
    # The middle column derivative is reconstructed by Euler homogeneity.
    M = []
    for i,(ell,F) in enumerate(zip((X,1,z),(R,T,U))):
        dx,dz = F.derivative(0),F.derivative(2)
        grad = (dx,2*F-X*dx-z*dz,dz)
        M.append([3*ell*df+(2*F if i==j else 0) for j,df in enumerate(grad)])
    require(det3(M)==8*J, "Jacobian")
    f = Y*R-T
    res = f.resultant(J,2)
    require(res==sylvester(f,J), "Sylvester determinant")
    factor = (b*X**2+(a+b-c)*X+a)**2
    p = res//factor
    require(factor*p==res, "exact division")
    grouped = {}
    for (i,j,d,e1,e2,e3,e4),value in p.to_dict().items():
        require(d==0 and e1+e2+e3+e4==10, "homogeneity")
        grouped.setdefault((int(i),int(j)),{})[e1,e2,e3,e4]=value
    out = {}
    for (i,j),terms in sorted(grouped.items()):
        k = 3*i+2*j
        out.setdefault(k,[]).append((i,(-1)**k * D.from_dict(terms)))
    require(set(out)==set(range(37))-{1,35}, "support")
    for k,row in out.items():
        require([i for i,f in row]==list(range(row[0][0],row[-1][0]+1,2)), k)
    aa,bb,cc,hh = D.gens()
    def endpoint(x,y):
        return 144*x**3*hh**2*(x+hh)*(x+4*hh)*(x*cc**2+hh*(x-y+cc)**2)
    require(out[0]==[(0,endpoint(aa,bb))], "constant")
    require(out[36]==[(8,endpoint(bb,aa))], "leading")
    print("Jacobian, Sylvester determinant and division agree.")
    print("P:",len(p),"terms,",len(grouped),"blocks,",len(out),"powers.")
    return out


def chart(data, geo, num, den):
    # geo lists (B,A,C), in increasing order of squared lengths.
    B,A,C0 = geo
    sub = (A*den,B*den,C0*den,C0*num)
    return {k:[p.compose(*sub) for _,p in row] for k,row in data.items()}


def signchecks(data):
    collected=[]
    def check(p,sign):
        x = (sign*p).coeffs()
        require(x and min(x)>0, (label,len(collected),sign))
        collected.append((len(x),int(min(x)),int(max(x))))
    def report():
        print(label, "tests:",len(collected),"nonzero coefficients:",
              sum(n for n,m,M in collected),"minimum absolute:",
              min(m for n,m,M in collected))
        collected.clear()
    def det(i,j):
        A,B=row[i]; C0,D0=row[j]
        return A*D0-B*C0
    N = (2*u+v,2*u+v+w,2*u+2*v+w)
    O = (u**2*(1+w),(u+v)**2*(1+w),
         (u**2+(u+v)**2)*(1+w)+2*u*(u+v)*w)
    for label,geo in [('N',N),('O',O)]:
        row = chart(data,geo,t,2*(1+t))
        for k in (0,2,3,4,5,7,10,26,29,31,32,33,34,36):
            wanted = -1 if k in (2,3,7,29,33,34) else 1
            for p in row[k]:
                check(p,(-1)**k * wanted)
        # The rows below are the d_k, with (-1)^k already incorporated.
        for k in (9,12,14,16,20,22,24,27,28):
            require(len(row[k])==2, k)
        for k in (9,12,16,22):
            check(row[k][0],-1)
        for k in (14,20,24):
            check(row[k][0],1)
        check(row[16][1],1)
        check(row[20][1],-1)
        check(row[27][1],-1)
        check(row[28][1],1)
        for i,j in ((12,14),(14,16),(20,22),(22,24)):
            check(det(i,j),1)
        check(det(27,28),-1)
        L,M,K = row[18]
        check(K,1)
        for i in (16,20):
            A,B = row[i]
            check(L*B**2-M*A*B+K*A**2,-1)
        if label=='N':
            check(row[8][0],1)
        else:
            check(row[11][0],1)
            check(row[11][1],-1)
            check(row[13][1],1)
            for i,j in ((9,14),(9,11),(11,13)):
                check(det(i,j),1)
        report()
    s=u+v+w
    for label,geo,num,den in [
        ('N-low',N,7*t,16*(1+t)),
        ('N-1',(s,s+5*v,s+6*v+w),t,2*(1+t)),
        ('N-2',(s,s+5*(v+w),s+6*v+5*w),t,2*(1+t)),
        ('N-high',(u+v,6*(u+v)+w,6*(u+v)+v+w),7+8*t,16*(1+t))]:
        row=chart({k:data[k] for k in (8,9)},geo,num,den)
        if label=='N-high':
            A,B = row[9]
            check(A+64*B,-1)
        else:
            check(det(8,9),-1)
        report()


def combinatorics():
    # Only these signs are needed. Deleting the others can only reduce
    # the number of changes in the d-sequence.
    for region in ('N','O'):
        fixed={7:1,10:1,26:1,29:1}
        pairs=[(12,14,1),(14,16,-1),(20,22,-1),(22,24,1),(27,28,1)]
        if region=='N':
            pairs.append((8,9,1))
        else:
            pairs.extend([(9,14,1),(9,11,1),(11,13,-1)])
        free=sorted({i for a,b,_ in pairs for i in (a,b)} | {16,18,20})
        keys=sorted(list(fixed)+free)
        vals=[]
        for signs in product([-1,1],repeat=len(free)):
            r=fixed.copy()
            r.update(zip(free,signs))
            if any(r[i]==r[j]==s for i,j,s in pairs):continue
            if r[16]==r[18]==r[20]==1:continue
            vals.append(sum(r[i]!=r[j] for i,j in zip(keys,keys[1:])))
        require(vals and min(vals)>=10, "variation")
        print(region,"admissible short sign patterns:",len(vals),
              "minimum changes:",min(vals))
    print("All exact checks passed.")


def check_exception(data):
    # The 18-variation proof needs its separate geometric case.
    cs = []
    for k in sorted(data):
        val = (-1)**k * sum(p(100,1,100,50)*20000**i for i,p in data[k])
        if val:
            cs.append(val>0)
    count = sum(x!=y for x,y in zip(cs,cs[1:]))
    require(count==20, "large-mass example")
    print("Example in the uniqueness region:", count, "sign changes.")


if __name__=='__main__':
    data = build()
    signchecks(data)
    check_exception(data)
    combinatorics()
