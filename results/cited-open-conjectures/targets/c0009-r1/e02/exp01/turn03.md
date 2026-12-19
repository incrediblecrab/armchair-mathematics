```python
from itertools import combinations
from collections import defaultdict
import numpy as np
from pysat.formula import IDPool
from pysat.solvers import Minisat22

def matrix(rows):
    return np.array([[c == "1" for c in r] for r in rows.split()], dtype=bool)

U = matrix("000011 001111 111111 111111")
V = matrix("111111 110111 001111 001111 000011 000001")
W = matrix("1111 1111 1110 1110 1100 1100")
A = np.zeros((20,20), dtype=bool)
A[:4,4:10], A[4:10,10:16], A[10:16,16:] = U,V,W
A[:4,10:16] = A[4:10,16:] = True
A[:4,16:] = ~(U @ V @ W)
A = A | A.T

# Count paths before deletion and subtract those containing the deleted vertex.
walks = {"D":(0,6,1,5,2,4,3), "R":(6,0,5,1,4,2,3)}
subs = np.array(list(combinations(range(20),7)), dtype=np.int16)
tally = {}
for start in range(20):
    S = (subs + start) % 20
    counts = []
    for order in walks.values():
        hits = S[np.all(~A[S[:,order[:-1]],S[:,order[1:]]],axis=1)]
        counts.append(len(hits) - np.bincount(hits.ravel(),minlength=20))
    for d in range(20):
        if start != d:
            tally[d,start] = tuple(int(c[d]) for c in counts)
nonzero = [v for (d,s),v in tally.items() if s != int(d == 0)]
assert len(nonzero) == 360 and min(min(v) for v in nonzero) > 0
assert all(tally[d,int(d == 0)] == (0,0) for d in range(20))
print("Nonzero cuts: min/max counts per orientation, in D,R order:",
      [(min(c),max(c)) for c in zip(*nonzero)],flush=True)

# Find a short list of *fixed* four-clause obstructions with empty common
# vertex intersection. Any deletion then leaves at least one proof intact.
Wit = defaultdict(dict)
for side,extreme in [("L",-1),("R",20)]:
    for S in combinations(range(20),6):
        T = sorted((*S,extreme))
        for t,order in walks.items():
            seq = [T[i] for i in order]
            spokes = []
            for u,v in zip(seq,seq[1:]):
                if extreme in (u,v):
                    spokes.append(v if u == extreme else u)
                elif A[u,v]:
                    break
            else:
                Wit[side,"+",min(spokes),max(spokes)].setdefault(S,t)
    for u,v,w in combinations(range(20),3):
        if A[u,v] and A[v,w]:
            Wit[side,"-",u,w][u,v,w] = "C"

patterns = []
for side,sign,q,r in list(Wit):
    if sign != "+":
        continue
    for p in range(20):
        keys = tuple(dict.fromkeys([(side,"+",p,p),(side,"+",q,r),
                                    (side,"-",min(p,q),max(p,q)),
                                    (side,"-",min(p,r),max(p,r))]))
        if all(k in Wit for k in keys):
            patterns.append(((side,p,q,r),keys))

def fixed_proofs(n):
    pool = IDPool()
    var = pool.id
    cnf = [[-var(("used",i,v)) for i in range(n)] for v in range(20)]
    for i in range(n):
        cnf.append([var(("pat",i,pat)) for pat,_ in patterns])
        active_keys = set()
        for pat,keys in patterns:
            for k in keys:
                cnf.append([-var(("pat",i,pat)),var(("key",i,k))])
                active_keys.add(k)
        active_sets = set()
        for k in sorted(active_keys):
            cnf.append([-var(("key",i,k))] + [var(("wit",i,S)) for S in Wit[k]])
            active_sets.update(Wit[k])
        for S in sorted(active_sets):
            for v in S:
                cnf.append([-var(("wit",i,S)),var(("used",i,v))])
    with Minisat22(bootstrap_with=cnf) as solver:
        if not solver.solve():
            return False
        model = set(solver.get_model())
    supports = []
    for i in range(n):
        pat,keys = next((p,ks) for p,ks in patterns if var(("pat",i,p)) in model)
        used = {v for v in range(20) if var(("used",i,v)) in model}
        support = set()
        print("extreme,p,q,r:",pat)
        for k in keys:
            S,t = min(((S,t) for S,t in Wit[k].items() if set(S) <= used),
                      key=lambda st:(len(set(st[0])-support),st[0]))
            support.update(S)
            print("  clause",k[1:],"from",t,S)
        supports.append(support)
        print("  seed vertices used:",sorted(support))
    assert not set.intersection(*supports)
    return True

for n in (2,3,4):
    print("Seeking cover by",n,"fixed contradictions",flush=True)
    if fixed_proofs(n):
        break
    print("No such cover of this size.",flush=True)
```
