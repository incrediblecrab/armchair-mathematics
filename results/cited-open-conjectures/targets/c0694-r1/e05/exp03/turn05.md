```python
from itertools import permutations, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Cadical195

# Local necessary tag test on ONE forced parallel matching. Keep every
# slot distinct. Compress on the output side by the stabilizer of the
# unordered split {0,1,2,3}|{4,5,6,7}; both groups contain translations.
P = list(permutations(range(8)))
swaps = list(combinations(range(8), 2))
def parity(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:]) % 2

def run(separate):
    group = []
    for p in P:
        if any((p[i]>>2)!=(p[0]>>2) for i in range(4)):
            continue
        if parity(p) or (separate and parity(p[:4])):
            continue
        group.append(p)
    assert all(tuple(x^d for x in range(8)) in group for d in range(8))
    ids, reps = {}, []
    for p in P:
        if p not in ids:
            u = len(reps)
            reps.append(p)
            for g in group:
                ids[tuple(g[a] for a in p)] = u
    assert len(ids) == len(group)*len(reps) == 40320
    # Merge all forbidden differences, including parallel edges.
    E = {}
    for u,p in enumerate(reps):
        for i,j in swaps:
            q = list(p)
            q[i],q[j] = q[j],q[i]
            v = ids[tuple(q)]
            assert u != v
            E.setdefault(tuple(sorted((u,v))),set()).update((0,i^j))
    print("group/order orbits/conflict graph:",len(group),len(reps),
          sorted(Counter(map(len,E.values())).items()),flush=True)
    # Finite-domain propagation: fixing a color at u restricts v to
    # these allowed colors. Encode both directions; if a difference
    # set is nearly full this is stronger than just binary conflicts.
    var = lambda u,c: 1+8*u+c
    with Cadical195() as s:
        for u in range(len(reps)):
            s.add_clause([var(u,c) for c in range(8)])
            for a,b in swaps:
                s.add_clause([-var(u,a),-var(u,b)])
        for (u,v),D in sorted(E.items()):
            for c in range(8):
                allowed = [c^a for a in range(8) if a not in D]
                s.add_clause([-var(u,c)]+[var(v,b) for b in allowed])
                s.add_clause([-var(v,c)]+[var(u,b) for b in allowed])
                for a in D:
                    s.add_clause([-var(u,c),-var(v,c^a)])
        s.add_clause([var(0,0)])
        # For the identity the split consists of two affine planes.
        # Its whole-slot exchanges inside either half have d=1,2,3.
        # GL(3,2) fixing this plane is transitive on 4,5,6,7. In
        # the larger output group it acts on this constraint system
        # (simultaneously relabel slots and outputs to preserve id).
        if not separate:
            q=list(P[0]); q[0],q[1]=q[1],q[0]
            s.add_clause([var(ids[tuple(q)],4)])
        s.conf_budget(180000 if not separate else 100000)
        start=monotonic()
        result=s.solve_limited()
        print("SAT result:",result,"conflicts:",s.accum_stats()['conflicts'],
              "seconds:",round(monotonic()-start,1),flush=True)
        if result is True:
            m=set(s.get_model())
            tag=[next(c for c in range(8) if var(u,c) in m) for u in range(len(reps))]
            hist=Counter()
            for u,p in enumerate(P):
                for i,j in swaps:
                    q=list(p); q[i],q[j]=q[j],q[i]
                    delta=tag[ids[p]]^tag[ids[tuple(q)]]
                    assert delta not in (0,i^j)
                    hist[delta]+=1
            print("all labeled exchange differences:",sorted(hist.items()))
            print("tags in lexicographic first-representative order:",''.join(map(str,tag)))
        return result

if run(False) is not True:
    run(True)
```
