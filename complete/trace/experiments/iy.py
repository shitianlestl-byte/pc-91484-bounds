from flint import fmpz_mpoly_ctx,fmpz_poly
from time import time
from collections import defaultdict
import math,sys,os
from pathlib import Path
base=Path(__file__).resolve().parent
A=fmpz_mpoly_ctx.get(['s','y','l','h','u'])
s,y,l,h,u=A.gens()
d=1-y
r=1+s+l*y*y+h
V=s+l*d*d+h
D=r**2-4*s
W=d*d-s
J=-2*D*V+3*h*((d*r+2*s)*V+y*D)+9*l*y*W*(h+d-s+l*y*d)
p=(d*d+s)*(r**3+12*r*s)-4*d*s*(3*r*r+4*s)
q=2*d*(r**3+12*r*s)-2*(d*d+s)*(3*r*r+4*s)
B=u*p*p-s*q*q
assert p*p-s*q*q==W*W*D**3
def res():
  st=time()
  F=J.resultant(B,0);print('res',F.degrees(),len(F),time()-st,flush=True)
  print('spec',str(F.subs({2:3,3:1,4:0}).factor())[:1800],flush=True)
  c,facts=F.factor();print('factor',c,[(x.degrees(),len(x),e,str(x)[:80]) for x,e in facts],time()-st,flush=True)
  P=max(facts,key=lambda x:x[0].degrees()[1])[0]
  print('spec0',[(x.degrees(),len(x),e,str(x)[:100]) for x,e in P.subs({4:0}).factor()[1]],time()-st,flush=True)
  return P
def build():
  import json
  path=base/'iy.json'
  if not path.exists():
    P=res()
    path.write_text(json.dumps([[*map(int,k),int(v)] for k,v in P.to_dict().items()]))
    return P
  return A.from_dict({tuple(a[:-1]):a[-1] for a in json.loads(path.read_text())})
if __name__=='__main__':build()
