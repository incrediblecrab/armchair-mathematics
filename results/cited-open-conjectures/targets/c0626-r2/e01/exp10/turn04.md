```python
from itertools import product, combinations
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec

V = list(product(range(2), repeat=3))
# Work in half-counts: sum 4 or 12, each coordinate sum divisible by 4.
E = [s for s in product(range(5), repeat=8)
     if sum(s) in (4,12)
     and all(sum(s[i]*V[i][j] for i in range(8))%4 == 0 for j in range(3))]
U = (1 << len(E))-1
le = [[sum(1<<j for j,s in enumerate(E) if s[i]<=a) for a in range(5)]
      for i in range(8)]
eq = [[le[i][a] ^ (le[i][a-1] if a else 0) for a in range(5)] for i in range(8)]
print("even projected 8/24-term witnesses:",len(E))

# For mixed vertices all parallel to one tag direction, an interior
# even count can realize either coefficient of that direction. Otherwise
# only the total tags of the fully used mixed vertices matter. Test even
# the adversarial choice of these total tags, independently at each vertex.
profiles = Counter()
suspects = Counter()
examples = []
maxlocks = Counter()
forcing = Counter()
for b in product(range(5),repeat=8):
    d = 47-2*sum(b)
    if d not in (1,3,5,7):
        continue
    mask = U
    for i,a in enumerate(b):
        mask &= le[i][a]
    assert mask
    # A vertex of positive even population 2b_i is locked if no
    # feasible projected row selects strictly between 0 and 2b_i there.
    locked = [i for i,a in enumerate(b) if a and not (mask & (le[i][a-1] ^ le[i][0]))]
    maxlocks[len(locked)] += 1
    # A failed labeling must use only locked, fully selectable, even
    # vertices. If others are also mixed, they cannot invalidate a hit:
    # an interior choice there only adds flexibility.
    choices = [(0,0)]
    for i in locked:
        f = mask & eq[i][b[i]]
        if f:
            choices += [(support | (1<<i), parity ^ f) for support,parity in choices]
    obstructions = [s for s,p in choices if p==mask and s.bit_count()<=8-d]
    from math import comb
    profiles[d] += comb(8,d)
    if not obstructions:
        forcing[d] += 1
        continue
    for odd in combinations(range(8),d):
        om = sum(1<<i for i in odd)
        failures = [s for s in obstructions if not s & om]
        if failures:
            suspects[d] += 1
            if len(examples)<10:
                examples.append((tuple(2*a+((om>>i)&1) for i,a in enumerate(b)),failures))
print("parallel directions: profiles, unresolved profiles:",
      sorted(profiles.items()), sorted(suspects.items()))
print("locked-vertex histogram on half-capacity vectors:",sorted(maxlocks.items()))
print("unresolved examples (population, masks with odd full-use parity on every row):",examples)

# Independently verify the local tag-sum facts that upgrade the previous
# turn's two-interior projection tests to results for arbitrarily many
# mixed vertices. Bits of a tag are its two F_2 coordinates.
hist = Counter()
for m in product(range(10),repeat=4):
    n=sum(m)
    if not 2<=n<=9:
        continue
    supp=[t for t in range(4) if m[t]]
    if len(supp)<2:
        continue
    for k in range(1,n):
        T=set()
        for x in product(*(range(v+1) for v in m)):
            if sum(x)==k:
                T.add(((x[1]+x[3])%2) | (2*((x[2]+x[3])%2)))
        assert all(any((a^b)==(c^d) for a in T for b in T)
                   for c,d in combinations(supp,2))
        if len(supp)==2:
            assert len(T)==2 and (min(T)^max(T))==(supp[0]^supp[1])
        else:
            assert len(T)>=3
        hist[len(supp),len(T)] += 1
print("interior tag set sizes (support size, attainable size):",sorted(hist.items()))
print("exact integer projection tools available:",
      {k:bool(find_spec(k)) for k in ('islpy','z3','pysmt')},
      {k:find_library(k) for k in ('isl','z3')})
```
