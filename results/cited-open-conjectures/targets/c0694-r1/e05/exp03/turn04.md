```python
from itertools import permutations, combinations
from collections import Counter
from math import factorial
from pysat.solvers import Glucose4

# A translation-invariant solution must activate every ordering of
# M={{(a,0),(a,1)}: a in F8}. Use the second coordinate to orient each
# edge. Output translations either reverse all eight pairs or none;
# neither changes the syndrome. Do NOT quotient by any input slot action.
#
# For two orderings differing by a whole-slot exchange (i,j), the two
# even lifts can agree outside these slots iff the tag difference is
# 0 or i^j. Verify this directly before using it as a conflict clause.
def syn(m):
    s = 0
    for i in range(8):
        if m >> i & 1:
            s ^= i
    return s

swaps = list(combinations(range(8), 2))
for i,j in swaps:
    for parity in (0,1):
        possible = {syn(a)^syn(b) for a in range(256)
                    if a.bit_count()%2 == parity for b in (a, a^(1<<i)^(1<<j))}
        assert possible == {0,i^j}

def mul(a,b):
    v = 0
    while b:
        if b&1: v ^= a
        a = (a<<1) ^ (11 if a&4 else 0)
        b >>= 1
    return v

P = list(permutations(range(8)))
def experiment(scales, frobs, budget):
    # These are genuine output actions (a,b)->(u*a^(2^k)+v,b).
    # All lifts preserve orientation; no additional tag offset.
    G = set()
    for k in frobs:
        f = list(range(8))
        for _ in range(k):
            f = [mul(x,x) for x in f]
        for u in scales:
            for v in range(8):
                G.add(tuple(mul(u,x)^v for x in f))
    ids, reps = {}, []
    for p in P:
        if p in ids: continue
        r = len(reps)
        reps.append(p)
        for g in G:
            ids[tuple(g[a] for a in p)] = r
    assert len(ids)==len(P)==len(G)*len(reps)
    edges = {}
    for u,p in enumerate(reps):
        for i,j in swaps:
            q = list(p)
            q[i],q[j] = q[j],q[i]
            v = ids[tuple(q)]
            assert v != u
            e = tuple(sorted((u,v)))
            edges.setdefault(e,set()).update((0,i^j))
    # Three syndrome bits plus the four other nonzero linear forms.
    # Agreement modulo <d> is agreement on two independent forms
    # annihilating d. This takes only four clauses per forbidden line.
    lit = lambda u,k: 7*u+k
    conflicts = set()
    for u,p in enumerate(reps):
        for i,j in swaps:
            q=list(p); q[i],q[j]=q[j],q[i]
            v=ids[tuple(q)]
            conflicts.add((min(u,v),max(u,v),i^j))
    with Glucose4() as S:
        for u in range(len(reps)):
            for k in (3,5,6,7):
                a=k&-k; b=k^a
                x,y,z=lit(u,a),lit(u,b),lit(u,k)
                for clause in ((x,y,-z),(-x,-y,-z),(x,-y,z),(-x,y,z)):
                    S.add_clause(clause)
        for u,v,d in sorted(conflicts):
            a,b = [k for k in range(1,8) if (k&d).bit_count()%2==0][:2]
            for s in (-1,1):
                for t in (-1,1):
                    S.add_clause([s*lit(u,a),t*lit(u,b),s*lit(v,a),t*lit(v,b)])
        for k in (1,2,4): S.add_clause([-lit(0,k)])
        S.conf_budget(budget)
        result=S.solve_limited()
        print("output group, vertices, edges, forbidden-difference sizes, SAT result:",
              len(G),len(reps),len(edges),sorted(Counter(map(len,edges.values())).items()),
              result, "conflicts",S.accum_stats()["conflicts"],flush=True)
        if result:
            model=set(S.get_model())
            tag=[sum(k for k in (1,2,4) if lit(u,k) in model) for u in range(len(reps))]
            for p in P:
                for i,j in swaps:
                    q=list(p); q[i],q[j]=q[j],q[i]
                    assert tag[ids[p]]^tag[ids[tuple(q)]] not in (0,i^j)
            print("all",factorial(8)*28,"ordered exchanges checked; tag histogram",Counter(tag),flush=True)
            print("tags in lexicographic orbit-representative order:",
                  ''.join(map(str,tag)) if len(tag)<=720 else "(translation-only local witness)",flush=True)
    return result

r = experiment(range(1,8), range(3), 25000)
if r is not True:
    r = experiment(range(1,8), (0,), 12000)
if r is not True:
    experiment((1,), (0,), 4000)
```
