```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
from time import monotonic

# A 19-vertex K4/AP6 avoider must have a vertex of red degree exactly 12:
# stripping outer edges bounds blue edges by 4n-10, giving max red degree
# >=12 at n=19. A red neighbourhood on 13 would be triangle-free, so its
# red degrees are <=5, contradicting the same blue-edge bound there.
# Study all possible ordered 12-vertex cores, including nonminimal ones.
n=12
E=list(combinations(range(n),2))
ix={e:i for i,e in enumerate(E,1)}
F=[[-ix[e] for e in combinations(T,2)] for T in combinations(range(n),3)]
F += [[ix[a,f],ix[b,f],ix[b,e],ix[c,e],ix[c,d]]
      for a,b,c,d,e,f in combinations(range(n),6)]
cores=[]
with Solver(name='cadical195',bootstrap_with=F) as s:
    while s.solve():
        M=s.get_model()[:len(E)]
        cores.append(sum(1<<i for i,v in enumerate(M) if v>0))
        s.add_clause([-v for v in M])
print("all ordered 12-cores by red size",dict(Counter(m.bit_count() for m in cores)),flush=True)

# For each insertion gap precompute AP6 constraints on the blue neighbours
# of one external vertex. Each constraint forbids either one or two bits.
requirements=[[] for _ in range(n+1)]
for g in range(n+1):
    seq=list(range(n))
    seq.insert(g,-1)
    for T in combinations(seq,6):
        if -1 not in T: continue
        a,b,c,d,e,f=T
        inside=outside=0
        for u,v in ((a,f),(b,f),(b,e),(c,e),(c,d)):
            if -1 in (u,v):
                outside |= 1<<max(u,v)
            else:
                inside |= 1<<(ix[min(u,v),max(u,v)]-1)
        requirements[g].append((inside,outside))
U=(1<<n)-1
def maximal_profiles(core,g):
    forbidden={p for q,p in requirements[g] if not (core&q)}
    free=U
    for p in forbidden:
        if p.bit_count()==1: free &= ~p
    masks=[free]
    for p in forbidden:
        if p.bit_count()!=2 or free&p!=p:continue
        lo=p&-p
        masks=list({m^bit for m in masks if p&m==p for bit in (lo,lo^p)}
                   | {m for m in masks if p&m!=p})
    return [m for m in masks if not any(h!=m and h&m==m for h in masks)]

sig=Counter()
gap_summary=Counter()
t=monotonic()
for ic,core in enumerate(cores):
    redpairs=[(1<<a)|(1<<b) for i,(a,b) in enumerate(E) if core>>i&1]
    profiles=[maximal_profiles(core,g) for g in range(n+1)]
    # Two external vertices can be joined by red only if the union of
    # their blue profiles meets every red edge of the core. This test is
    # necessary, not sufficient. Ordered gaps may be equal.
    possible=[(g,h) for g,h in combinations(range(n+2),2)
              if any(all(p&(x|y) for p in redpairs)
                     for x in profiles[g] for y in profiles[h-1])]
    sig[len(possible)]+=1
    if possible:
        gap_summary.update([(g,h-1) for g,h in possible])
    if monotonic()-t>110:
        print("profile scan limited to",ic+1,"cores",flush=True)
        break
print("core histogram by number of red-compatible gap pairs:",sorted(sig.items()))
print("gap frequencies:",sorted(gap_summary.items()))
```
