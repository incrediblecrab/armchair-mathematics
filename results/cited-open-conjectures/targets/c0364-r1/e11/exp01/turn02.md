```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/lr_unit_ties_lgpybepl")
sys.path.insert(0,str(work))
from common import *

src = r'''
from common import *
from itertools import combinations

# All triples here are PARENT row indices, zero based, with x,y,z >= 1.
ties=tuple((x,y,x+y-7) for x in range(1,8) for y in range(8-x,8))
pairhorn=set(tuple(tuple(sorted(set(range(8))-set(q))) for q in t)
             for t in horn(8) if len(t[0])==6)

# For distinct eligible x's and distinct y,z, subtract one from an
# eligible x. For repeated x do this to one copy before sorting.
# The resulting two-omission Horn slack is 2 - (lambda[x-1]-lambda[x]).
pairproof={}
for u,v in combinations(ties,2):
    if u[1]==v[1] or u[2]==v[2]: continue
    for s,t in ((u,v),(v,u)):
        h=(tuple(sorted((s[0]-1,t[0]))),tuple(sorted((s[1],t[1]))),
           tuple(sorted((s[2],t[2]))))
        if h in pairhorn:
            pairproof[u,v]=(s[0],h)
            break
    assert (u,v) in pairproof,(u,v)

@lru_cache(None)
def options(a,b,c):
    # For a lower unit Weyl at x,y,z, strictness at (x-1,y,z-1)
    # forces nu[z-1]>nu[z]. Strictness at (x-1,y+1,z) forces a
    # positive gap after y if y<7. Both use lambda[x-1]>lambda[x].
    return tuple(tuple(t for t in ties if t[0]==p+1
                       and (t[1]==7 or b>>t[1]&1) and c>>(t[2]-1)&1)
                 for p in corners(a))

def supports2():
    for a,b,c in supports():
        if a.bit_count()>3 or (a&1 and b.bit_count()>3): continue
        if a&1 and a>b: continue
        yield a,b,c

def assigns(a,b,c):
    ps=corners(a)
    ds=tuple(generic_d(a,b,c,p,True) for p in ps)
    for pat in product(*[(None,)+s for s in options(a,b,c)]):
        if sum(1 if t else max(1,min(4,d+1)) for t,d in zip(pat,ds))>3: continue
        ts=[t for t in pat if t]
        if len({t[1] for t in ts})>1 and len({t[2] for t in ts})>1: continue
        # Same y: two different x,z and y-1,y give a 2-omission
        # inequality. Same z: x,y distinct with z,z+1 gives one too.
        if len(ts)>=2:
            u,v=ts[:2]
            if u[1]==v[1]:
                y=u[1]
                h=(tuple(sorted((u[0],v[0]))),(y-1,y),tuple(sorted((u[2],v[2]))))
                assert h in pairhorn
                if b>>(y-1)&1: continue
            else:
                z=u[2]
                if z==7: raise AssertionError((u,v))
                h=(tuple(sorted((u[0],v[0]))),tuple(sorted((u[1],v[1]))),(z,z+1))
                assert h in pairhorn
                if c>>z&1: continue
        yield pat
'''
(work/"assign.py").write_text(src)
from assign import *
from hashlib import sha256
print("distinct tie pairs with explicit size-six Horn contradiction",len(pairproof))
print("certificate SHA256",sha256(repr(sorted(pairproof.items())).encode()).hexdigest())
hist=Counter()
active=Counter()
examples={}
for a,b,c in supports2():
    anypat=False
    for pat in assigns(a,b,c):
        anypat=True
        ts=[t for t in pat if t]
        typ="single" if len(ts)==1 else "same y" if ts[0][1]==ts[1][1] else "same z"
        key=(len(pat),len(ts),typ)
        hist[key]+=1
        examples.setdefault(key,(a,b,c,pat))
    active[anypat]+=1
print("supports with/without assignment",dict(active))
print("remaining relaxed assignments",sorted(hist.items()))
print("representatives",sorted(examples.items()))
```
