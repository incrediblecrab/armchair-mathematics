```python
# Fold each parent at pivot i=+1. Its free truth table g then has degree <=5;
# its quintic part is exactly the quintic part of the parent avoiding i.
# Thus in the zero bucket we need two ordinary Boolean quartics, optimizing
# L(g)+2 E g and L(h), respectively. Nonzero matching only concerns common bits.
import itertools, math, time
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
from functools import lru_cache

@lru_cache(None)
def grid(shape):
    return list(itertools.product(*(range(s+1) for s in shape)))
@lru_cache(None)
def diff(s):
    return [(v,(-1)**(sum(s)-sum(v))*math.prod(math.comb(a,b) for a,b in zip(s,v))) for v in grid(s)]
def inc(v,w):
    return tuple(a+b for a,b in zip(v,w))
def sub(v,w):
    return tuple(a-b for a,b in zip(v,w))
def moments(sh,tab):
    den=2**sum(sh); L=m=0
    for v,b in zip(grid(sh),tab):
        t=(1-2*int(b))*math.prod(math.comb(a,i) for a,i in zip(sh,v))
        L+=t*(sum(sh)-2*sum(v)); m+=t
    return Q(L,den),Q(m,den)
def make(sh,c,offset,rows):
    # All translates of each minimal forbidden mixed difference vanish.
    ix={v:j+offset for j,v in enumerate(grid(sh))}
    sig={}
    for s in grid(sh):
        d=sum(s); private=any(s[c:])
        if d==5 and not private:
            sig[s[:c]]=dict((ix[v],a) for v,a in diff(s))
        if not ((d==5 and private) or (d==6 and not private)): continue
        for start in grid(sub(sh,s)):
            rows.append({ix[inc(start,v)]:a for v,a in diff(s)})
    return sig
def solve(common,privs,weights,lim):
    shapes=[common+p for p in privs]
    rows=[]; sigs=[]; obj=[]; offsets=[]
    for sh,w in zip(shapes,weights):
        offsets.append(len(obj))
        sigs.append(make(sh,len(common),len(obj),rows))
        obj.extend(2*math.prod(math.comb(a,i) for a,i in zip(sh,v))*
                   (sum(sh)-2*sum(v)+w)/2**sum(sh) for v in grid(sh))
    if len(shapes)==2:
        for s,row in sigs[0].items():
            rows.append(row | {j:-a for j,a in sigs[1][s].items()})
    ri=[];ci=[];va=[]
    for i,r in enumerate(rows):
        for j,x in r.items(): ri.append(i);ci.append(j);va.append(x)
    n=len(obj)
    A=coo_matrix((va,(ri,ci)),shape=(len(rows),n)).tocsc()
    out=milp(obj,integrality=np.ones(n),bounds=Bounds(0,1),
             constraints=LinearConstraint(A,0,0),options=dict(time_limit=lim,mip_rel_gap=0))
    if out.x is None: return None
    bits=np.rint(out.x).astype(int)
    assert np.max(np.abs(A@bits),initial=0)==0
    tabs=np.split(bits,offsets[1:]); ms=[moments(sh,t) for sh,t in zip(shapes,tabs)]
    val=sum(L+w*m for (L,m),w in zip(ms,weights))/len(weights)
    encs=[hex(sum(int(b)<<i for i,b in enumerate(t))) for t in tabs]
    return val,ms,encs,out.status
best={0:Q(3,2),2:Q(9,4)}
ts=time.monotonic()
for sh in [(3,2),(4,2),(3,3),(4,3),(3,2,2),(4,4),(3,3,2),(4,2,2),(3,3,3),
           (4,3,2),(2,2,2,2),(4,4,2),(3,3,2,2),(4,4,3),(4,3,3),(3,3,3,2)]:
    result=[]
    for w in [0,2]:
        ans=solve((),[sh],[w],2.0)
        result.append(None if ans is None else (str(ans[0]),ans[-1]))
        if ans and ans[0]>best[w]:
            best[w]=ans[0]; print("record quartic",sh,w,ans,flush=True)
    print("quartics",sh,result,flush=True)
print("zero bucket attained",(best[0]+best[2])/2,flush=True)
top=Q(15,8)
for common in [(3,2),(4,1),(3,3),(2,2,1),(4,2),(3,2,1),(4,3),(3,2,2)]:
    for p,q in [((2,),(2,)),((2,),(3,)),((3,),(3,)),((2,1),(2,)),((2,2),(2,))]:
        if time.monotonic()-ts>245: break
        ans=solve(common,[p,q],[2,0],4)
        if ans and ans[0]>top:
            top=ans[0]; print("record shared",common,p,q,ans,flush=True)
        print("shared",common,p,q,None if ans is None else (str(ans[0]),ans[-1]),flush=True)
print("best shared or starting value",top)
```
