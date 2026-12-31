"""Extend the compact projection argument over a closed two-dimensional triangle of shapes.
Rerun with standard Python, no arithmetic libraries needed.
"""
from family import *
from functools import cache
from struct import pack
from math import factorial
from math import prod
from pathlib import Path
import sys

# A,B,C are squared lengths. The input below fixes C=10.
VERTICES=((149,99,10),(151,99,10),(150,101,10))
TOP=77

def shape_rows(blocks,axis):
    # Homogenize by the sum of the three barycentric shape coordinates.
    points=[p[axis:]+p[:axis] for p in VERTICES]
    g=2+isqrt(max(p[2] for p in points)-1)+1
    @cache
    def terms(a,b,c,d):
        if a+b+c+d==0:return {(0,0,0):1}
        powers=[a,b,c,d]
        k=next(i for i,n in enumerate(powers) if n)
        powers[k]-=1
        res=defaultdict(int)
        for key,m in terms(*powers).items():
            for j,p in enumerate(points):
                idx=list(key)
                idx[j]+=1
                res[tuple(idx)]+=m*(p[k] if k!=3 else 1)
        return res
    allrows=defaultdict(lambda:defaultdict(int))
    for (i,j),block in blocks.items():
        for e,v in block.items():
            a,b,c,h=(ex(e,k) for k in [A,B,C,H])
            for z,m in terms(a,b,c,h).items():
                allrows[z][3*i+2*j,i,h]+=v*m
    assert len(allrows)==66
    return [from_geo(allrows[key],1,TOP,g) for key in sorted(allrows,key=lambda s:(-max(s),s))]

def controls(blocks,axis,center):
    if center:
        p=(150,100,10)
        geo=p[axis:]+p[:axis]
        meshes=[matrices(blocks,geo,1,75,3+isqrt(geo[2]-1))]
    else:
        meshes=shape_rows(blocks,axis)
    # Use the same positive factorial normalization as the optional second route.
    factor=prod(factorial(n)//weights(n)[0] for n in (36,8,10))
    return [x*factor for i in range(9) for t in range(11) for mesh in meshes for x in mesh[i][t]]

def export(blocks,center,compare,folder):
    path=folder/('controls-center.bin' if center else 'controls-region.bin')
    with path.open('wb') as f:
        for axis in range(3):
            w=controls(blocks,axis,center)
            if compare:
                from export_controls import build
                assert w==build(blocks,axis,center)
            sh=max(abs(x) for x in w).bit_length()-169
            assert sh>0
            mask=(1<<60)-1
            for t in w:
                u=t>>sh
                f.write(pack('<qqq',u & mask,(u>>60)&mask,u>>120))
            print(path.name,'axis',axis,'entries',len(w),'shift',sh,
                  'exact cross-check' if compare else 'standard Python',flush=True)

if __name__=='__main__':
    base=Path(__file__).resolve().parent/'generated'
    base.mkdir(exist_ok=True)
    P=rebuild()
    for center in (True,False): export(P,center,'--compare' in sys.argv,base)

