```python
from pathlib import Path
import sys, time
from collections import Counter, defaultdict
D, = Path(".").glob("twohub-*/dp.py")
sys.path.insert(0,str(D.resolve().parent))
from dp import DP,T,arcs,splits,opposite
d=DP()
t=time.monotonic()
d.bases(); d.saturate('N'); d.sectors()
def n(k,u):
    return len(d.by[k,u])
for k in 'NS':
    by=defaultdict(list)
    for u in arcs:
        by[u[2].bit_count()].append((n(k,u),u))
    print(k,"(number of seam labels, total tables, largest bucket, geometry)")
    for p,l in sorted(by.items()):
        print(p,sum(i for i,_ in l),*max(l))
print("one-sector pair images, excluding S/S at final join:",
      sum(n('S',u)*n('S',v) for u,v,z in splits))
print("largest chain seeds",sorted(((n('S',u)*n('S',v),u,v,z) for u,v,z in splits),reverse=True)[:8])
print("preparation seconds",round(time.monotonic()-t,2),flush=True)

# Retain a smaller exact grammar first: both split endpoints on the seam.
# Chains are built left to right, so a prefix always starts on the seam.
# Grow one cyclic interval at a time: an interval can depend on itself only
# by appending an interval made entirely of private boundary vertices.
def chains(d, targets, deadline):
    from collections import deque
    for z in targets:
        rules=[(u,v) for u,v,w in splits if w==z]
        recur=[v for u,v in rules if u==z]
        assert all(v[0]==v[1]==8 and v[2]==0 for v in recur)
        assert not any(v==z and u!=z and u[2]==0 and u[0]!=8 for u,v in rules)
        def add(a,b):
            T.chain(a,b)
            d.insert(('C',z),('chain',a,b))
        d.q.clear()
        for u,v in rules:
            for a in list(d.by['S',u]) + ([] if u==z else list(d.by['C',u])):
                for b in list(d.by['S',v]):
                    add(a,b)
        while d.q:
            key,a=d.q.popleft()
            if key!=('C',z) or a not in d.by[key]:continue
            for v in recur:
                for b in list(d.by['S',v]):
                    add(a,b)
        print("chain",z,"retained",n('C',z),"cumulative images",d.count['image','C'],
              "seconds",round(time.monotonic()-t,1),flush=True)
        if time.monotonic()>deadline:return False
    return True

# First close the nonwrapping intervals on 0,...,7, a finite acyclic subgrammar.
straight=sorted((u for u in arcs if u[0]<u[1]<8 and u[2]==sum(1<<j for j in range(u[0],u[1]+1))),
                key=lambda u:(u[2].bit_count(),u))
assert len(straight)==28
assert all(u in straight and v in straight for u,v,z in splits if z in straight)
ok=chains(d,straight,t+210)
print("completed all nonwrapping chains",ok,flush=True)
if ok:
    # Quick exact join with a single sector on the complementary wrapping arc.
    hist=Counter(); best=None
    for u in straight:
        for v in arcs:
            if not opposite(u,v):continue
            for a in d.by['C',u]:
                for b in d.by['S',v]:
                    for m in range(4):
                        w=T.close_arcs(a,b,m)
                        hist[w.bit_count()]+=1
                        if best is None or w.bit_count()<best[0]:
                            best=(w.bit_count(),u,v,a,b,m,w)
    print("C(straight)/S(complement) final images",sum(hist.values()),"histogram",sorted(hist.items()),
          "minimum",best,flush=True)
```
