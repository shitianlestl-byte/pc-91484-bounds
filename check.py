"""Rerun the three eliminations and verify all the shape and squared-radius charts."""
from exactbox import check,swapy
from project import build,L,H,S,Y
from pathlib import Path

def charts(Y0,W,W2):
    # l = squared altitude and h = squared core radius with base length 2.
    yield 'A',W,(0,27,10),(1,20,10),2,(0,1,1),'low'
    yield 'B',W.compose(S,Y,3+2*H+(1+H)*L,2+H),(0,0,0),(0,0,0),4
    tail=swapy(Y0)
    for name,interval,limit in [('C',(100,324,300),2),('D',(128,200,100),2),('E',(108,128,100),4)]:
        for i,bounds in enumerate([(27,60,10),(6,16,1),(16,100,1)],1):
            P=W2 if i==1 and name=='D' else W
            yield name+str(i),P,bounds,interval,limit
        yield name+'4',W.compose(S,Y,100+L,H),(0,0,0),interval,0,(2,3,3)
        yield name+'5',tail,(0,1,10),interval,limit,(0,0,0)

def verify(parameters):
    total=0
    accepted=0
    rows=[]
    for label,poly,*options in charts(*parameters):
        print(label,end=' ')
        table,n=check(poly,*options)
        rows.append('  '+str(table))
        total+=n
        accepted+=sum(map(len,table))
    data='def certificates : List (List (List Nat)) := [\n'+',\n'.join(rows)+'\n]'
    assert data+'\n' in Path(__file__).with_name('Mesh.lean').read_text(encoding='utf-8')
    print('All certificates agree with Mesh.lean.',len(rows),'charts,',total,'cells,',accepted,'leaves.')
if __name__=='__main__': verify(build())
