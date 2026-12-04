```python
from pathlib import Path
import sys
work = Path("rankgate_2unb7eo8").resolve()
sys.path.insert(0, str(work))
import rg14 as g

source = r'''
import numpy as np
from collections import Counter
import rg14 as g

def asarray(S):
    b = S.to_bytes((g.N+7)//8, "little")
    return np.unpackbits(np.frombuffer(b,dtype=np.uint8), bitorder="little")[:g.N]

class Ordering:
    def __init__(self, perm):
        self.p = np.array(perm,dtype=int)
        self.bad = [g.pack(asarray(g.bad[j])[self.p]) for j in perm]
        self.w = [g.weights[j] for j in perm]
    def cover(self,S,look=1,verify=False):
        rem = self.w.copy()
        live = g.pack(asarray(S)[self.p])
        cost = 0
        while live:
            cand = live
            clique = []
            while cand:
                b = cand & -cand
                j = b.bit_length()-1
                if look>1 and clique:
                    other = cand ^ b
                    best = (self.bad[j]&cand).bit_count()
                    for _ in range(look-1):
                        if not other:
                            break
                        b2 = other & -other
                        other ^= b2
                        v = b2.bit_length()-1
                        merit = (self.bad[v]&cand).bit_count()
                        if merit>best:
                            j,best = v,merit
                clique.append(j)
                cand &= self.bad[j]
            charge = min(rem[j] for j in clique)
            cost += charge
            if verify:
                assert charge>0
                for a,j in enumerate(clique):
                    assert all((self.bad[j]>>v)&1 for v in clique[:a])
            for j in clique:
                rem[j] -= charge
                if rem[j]==0:
                    live ^= 1<<j
        if verify:
            assert all(rem[k]==0 for k,j in enumerate(self.p) if (S>>int(j))&1)
        return cost

degree = [g.weight(b) for b in g.bad]
orders = [
    sorted(range(g.N),key=lambda j:(degree[j],-g.weights[j],j)),
    sorted(range(g.N),key=lambda j:(-degree[j],-g.weights[j],j)),
    sorted(range(g.N),key=lambda j:(-g.weights[j],degree[j],j)),
    sorted(range(g.N),key=lambda j:(g.types[j][0]+g.types[j][2],degree[j],j)),
]
modes = [(0,1),(1,1),(0,5),(2,1),(3,3),(1,5),(0,16)]
def first_pass(verbose=False):
    leaves,_ = g.frontier()
    remaining = dict(leaves)
    best = {p:g.weight(S) for p,S in leaves}
    cert = {}
    objects = {}
    for idx,look in modes:
        if not remaining:
            break
        if idx not in objects:
            objects[idx] = Ordering(orders[idx])
        o = objects[idx]
        costs = []
        for p,S in list(remaining.items()):
            val = o.cover(S,look)
            best[p] = min(best[p],val)
            costs.append(val)
            if val <= g.M:
                assert o.cover(S,look,True)==val
                cert[p] = (idx,look,val)
                del remaining[p]
        if verbose:
            print("order/look",idx,look,"tested",len(costs),"remaining",len(remaining),
                  "range", (min(costs),max(costs)), flush=True)
    return remaining,best,cert
'''
(work/"covers14.py").write_text(source)
import covers14 as c
remaining,best,cert = c.first_pass(True)
print("remaining first gate:",sorted(__import__("collections").Counter(p[0] for p in remaining).items()))
print("worst still-open branches (bound, raw, twin classes, isolated weight, path):")
for p in sorted(remaining,key=lambda p:-best[p])[:12]:
    S = remaining[p]
    groups = {}
    for j in g.bits(S):
        k = g.bad[j]&S
        groups[k] = groups.get(k,0)+g.weights[j]
    print(best[p],g.weight(S),len(groups),groups.get(0,0),p)
print("verified cover costs:",(min(x[2] for x in cert.values()),max(x[2] for x in cert.values())) if cert else None)
import json
(work/"pass2.json").write_text(json.dumps([[list(p),*cert[p]] for p in sorted(cert)]))
```
