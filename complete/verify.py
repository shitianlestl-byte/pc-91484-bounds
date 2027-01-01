"""Optional independent starting count for PC-91484. Python 3.10+, stdlib only.

All calculations are in Z[i]. See verification.md for the analytic argument.
Run python verify.py in this directory. No network or external dependencies.
"""
from itertools import combinations
from pathlib import Path

D = 10**24
B = 10**8
O = (0, 0)
ZERO = (0, 0, 0)
UNIT = tuple(tuple(int(i == j) for j in range(3)) for i in range(3))


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def plus(z, w):
    return z[0]+w[0], z[1]+w[1]


def times(z, w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]


def neg(z):
    return -z[0], -z[1]


def dot(row, col):
    z = O
    for i in range(3):
        z = plus(z, times(row[i], col[i]))
    return z


def aspoly(v):
    if isinstance(v, Poly):
        return v
    return Poly({ZERO: (v, 0) if isinstance(v, int) else v})


class Poly(dict):
    """Sparse polynomials in z1,z2,z3. A coefficient is (real, imaginary)."""

    def __add__(self, other):
        out = Poly(self)
        for k, v in aspoly(other).items():
            out[k] = plus(out.get(k, O), v)
        return out

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: neg(v) for k, v in self.items()})

    def __sub__(self, other):
        return self + (-aspoly(other))

    def __mul__(self, other):
        out = Poly()
        for k, v in self.items():
            for j, w in aspoly(other).items():
                h = k[0]+j[0], k[1]+j[1], k[2]+j[2]
                out[h] = plus(out.get(h, O), times(v, w))
        return out

    __rmul__ = __mul__

    def __pow__(self, n):
        out = aspoly(1)
        for _ in range(n):
            out = out*self
        return out


def equations(centers):
    x, y, z = [Poly({ZERO: centers[i], UNIT[i]: (B, 0)}) for i in range(3)]
    u, v, w = 22*x**3, 21*y**3, 20*z**3
    r1 = 2*D**6 + 22*v*v + 21*w*w + 23*v*w
    r2 = 2*D**6 + 22*u*u + 20*w*w + 21*u*w
    r3 = 2*D**6 + 21*u*u + 20*v*v + 19*u*v
    return (u+v+w-D**3, x*x*r1-z*z*r3, y*y*r2-z*z*r3)


def contraction(centers, index):
    g = equations(centers)
    L = [[f.get(k, O) for k in UNIT] for f in g]
    adj = []
    for i in range(3):
        a, b = (i+1) % 3, (i+2) % 3
        row = []
        for j in range(3):
            u, v = (j+1) % 3, (j+2) % 3
            row.append(plus(times(L[u][a], L[v][b]), neg(times(L[u][b], L[v][a]))))
        adj.append(row)
    keys = set().union(*g)
    check(max(map(sum, keys)) == 8, 'degree')
    columns = {k: [f.get(k, O) for f in g] for k in keys}
    det = dot(adj[0], columns[UNIT[0]])
    lower = max(map(abs, det))
    check(lower > 0, ('singular', index))
    factors = []
    for i in range(3):
        upper = 0
        for k, col in columns.items():
            v = dot(adj[i], col)
            if sum(k) == 1:
                check(v == (det if k == UNIT[i] else O), ('adjugate', index, k))
            else:
                upper += max(1, sum(k))*(abs(v[0])+abs(v[1]))
        check(0 < upper < lower, ('contraction', index, i))
        factors.append(lower // upper)
    return min(factors)


def inside(z):
    x, y = z
    return x-B > 0 and 3*(x-B)**2 > (abs(y)+B)**2


def outside(z):
    x, y = z
    return x+B < 0 or (abs(y) > B and (abs(y)-B)**2 > 3*max(0, x+B)**2)


def main():
    text = Path(__file__).with_name('centers.txt').read_text(encoding='ascii')
    data = [tuple(map(int, s.split())) for s in text.splitlines() if s.strip()]
    check(len(data) == 138 and all(len(t) == 6 for t in data), 'input shape')
    gap = min(max(abs(i-j) for i, j in zip(a, b)) for a, b in combinations(data, 2))
    check(gap > 2*B, 'overlapping boxes')
    ids, ratios = [], []
    for i, t in enumerate(data, 1):
        centers = [t[j:j+2] for j in (0, 2, 4)]
        ratios.append(contraction(centers, i))
        if all(map(inside, centers)):
            check(all(y == 0 for x, y in centers), ('conjugation', i))
            ids.append(i)
        else:
            check(any(map(outside, centers)), ('sector boundary', i))
    check(len(ids) == 7, 'inside count')
    check(len(data) == 3*(8*8-2*9), 'projective count')
    print('Gaussian-integer certificate for PC-91484')
    print('Data: squared opposite sides (20,21,22), masses (22,21,20), H=2')
    print('Center denominator', D, 'polydisc radius numerator', B)
    print('Minimum coordinate separation in integer units:', gap)
    print('Disjoint contraction polydiscs:', len(data))
    print('Linear coefficient checks:', 9*len(data))
    print('Contraction row checks:', 3*len(data))
    print('Minimum floor of determinant bound divided by residual bound:', min(ratios))
    print('Strictly inside, centered on the real space:', ids)
    print('Strictly outside:', len(data)-len(ids))
    print('All exact checks passed.')


if __name__ == '__main__':
    main()
