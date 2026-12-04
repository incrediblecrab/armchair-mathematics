```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from math import comb, factorial
from pysat.solvers import Solver

profiles = [(4,4,4,4), (4,4,4,3), (4,4,4,2), (4,4,3,3)]
multi = [m for m in range(1,16) if m.bit_count() >= 2]
perms = list(permutations(range(4)))
maps = [{m: sum(1 << p[i] for i in range(4) if (m >> i) & 1)
         for m in range(1,16)} for p in perms]
pairs = list(combinations(range(4),2))
def image(t, mp):
    return tuple(sorted(mp[m] for m in t))
def common(t,i,j):
    return 2 + sum(not (m & ((1<<i)|(1<<j))) for m in t)

templates = []
for s in profiles:
    raw, reps, kept, labelled = 0, set(), [], 0
    singles = tuple(1<<i for i in range(4) for _ in range(s[i]))
    for d in combinations_with_replacement(multi,21-sum(s)):
        if sum(m.bit_count() for m in d) != 28-sum(s):
            continue
        if any(s[i]+sum((m>>i)&1 for m in d)!=7 for i in range(4)):
            continue
        raw += 1
        t = tuple(sorted(singles+d))
        reps.add(min(image(t,mp) for mp in maps))
    hist = Counter()
    for t in sorted(reps):
        orbit = len({image(t,mp) for mp in maps})
        labelled += orbit
        ns = tuple(sorted(common(t,i,j) for i,j in pairs))
        hist[ns] += 1
        if max(ns) <= 12:
            kept.append(t)
    mult = factorial(4)
    for count in Counter(s).values():
        mult //= factorial(count)
    assert labelled == raw*mult
    templates.extend(kept)
    print("profile",s,"fixed-profile multisets",raw,"root-labelled multisets",labelled,
          "orbits",len(reps),"after common-red <= 12",len(kept),
          "common-red sizes by orbit",dict(sorted(hist.items())),flush=True)

# For each common-red set of size 12, the two complementary roots must
# realize a RED EDGE of exactly the prescribed two local red degrees.
# Compute these rooted possibilities from the ordered definitions.
n = 12
E = list(combinations(range(n),2))
var = {p:i+1 for i,p in enumerate(E)}
cnf = [[-var[a,b],-var[a,c],-var[b,c]] for a,b,c in combinations(range(n),3)]
for a,b,c,d,e,f in combinations(range(n),6):
    cnf.append([var[a,f],var[b,f],var[b,e],var[c,e],var[c,d]])
masks, ec, rootdegrees = [], Counter(), Counter()
with Solver(name="g4",bootstrap_with=cnf) as solver:
    while solver.solve():
        bits = [x>0 for x in solver.get_model()[:len(E)]]
        mask = sum(int(x)<<i for i,x in enumerate(bits))
        masks.append(mask)
        deg = [0]*n
        for bit,(i,j) in zip(bits,E):
            if bit:
                deg[i]+=1
                deg[j]+=1
        ec[sum(bits)] += 1
        for bit,(i,j) in zip(bits,E):
            if bit:
                rootdegrees[tuple(sorted((deg[i],deg[j])))] += 1
        solver.add_clause([-(i+1) if b else i+1 for i,b in enumerate(bits)])
print("12-vertex ordered catalogue by red edge count:",dict(ec),
      "red-edge occurrences by endpoint degrees:",dict(sorted(rootdegrees.items())),flush=True)
survivors = Counter()
for t in templates:
    s = tuple(t.count(1<<i) for i in range(4))
    ok = True
    for i,j in pairs:
        if common(t,i,j)==12:
            u,v = sorted(set(range(4))-{i,j})
            ok &= tuple(sorted((1+s[u],1+s[v]))) in rootdegrees
    if ok:
        survivors[tuple(sorted(s,reverse=True))]+=1
print("templates surviving the two exact local tests:",dict(survivors))
```
