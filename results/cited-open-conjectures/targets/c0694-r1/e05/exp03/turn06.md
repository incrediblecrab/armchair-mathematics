```python
from itertools import combinations, permutations, product
from collections import Counter
from pysat.solvers import Cadical195

# Extend the verified parallel-matching tags by one shell. Test a specific
# repair rule: a second defect may be created in slots k,l only if
# k^l == i^j for the first defective slots i,j. No slot-order symmetry.
# For fixed d and fixed allocation of two parallel edges to each slot
# pair {i,i^d}, repairs then stay inside a finite 6^4 box.
text = "0416352672351662270243713417052762136547025320314731203602433113652762"
P = list(permutations(range(8)))
def parity(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2
G = [g for g in P if not parity(g) and
     all((g[i]>>2)==(g[0]>>2) for i in range(4))]
tags = {}
r = 0
for p in P:
    if p not in tags:
        for g in G:
            tags[tuple(g[a] for a in p)] = int(text[r])
        r += 1
assert r == 70 and len(tags) == 40320

def test(d, alloc):
    slots = [(i,i^d) for i in range(8) if i<(i^d)]
    opts = []
    for a,b in alloc:
        labels = {2*a,2*a+1,2*b,2*b+1}
        opts.append([(tuple(sorted(s)),tuple(sorted(labels-set(s))))
                     for s in combinations(sorted(labels),2)])
    base, one, two = {}, {}, {}
    for q in product(*opts):
        defects = sum(a[0]//2 != a[1]//2 for a,b in q)
        if defects>2: continue
        w = [None]*8
        for (i,j),(a,b) in zip(slots,q):
            w[i],w[j] = a,b
        w = tuple(w)
        if defects==0: base[w] = tags[tuple(a//2 for a,b in w)]
        elif defects==1: one[w] = len(one)
        else: two[w] = len(two)
    assert (len(base),len(one),len(two)) == (16,128,384)
    pinned = Counter()
    cols = [[] for _ in range(8*len(two))]
    for w,u in one.items():
        seen = Counter()
        for i,j in slots:
            for a,b in product(range(2),repeat=2):
                v = list(map(list,w))
                v[i][a],v[j][b] = v[j][b],v[i][a]
                off = (i if v[i][0]>v[i][1] else 0) ^ (j if v[j][0]>v[j][1] else 0)
                v = tuple(tuple(sorted(s)) for s in v)
                if v in base:
                    pinned[8*u+(base[v]^off)] += 1
                    seen[0]+=1
                elif v in two:
                    for c in range(8):
                        cols[8*two[v]+c].append(8*u+(c^off))
                    seen[2]+=1
        assert seen == {0:2,2:12}
    assert len(pinned)==256 and max(pinned.values())==1
    assert all(len(set(col))==len(col)==4 for col in cols)
    surviving = [j for j,col in enumerate(cols) if not any(k in pinned for k in col)]
    avail = {k:[] for k in range(1024) if k not in pinned}
    for j in surviving:
        for k in cols[j]: avail[k].append(j+1)
    hist = Counter(map(len,avail.values()))
    status, nactive = False, 0
    if not hist[0]:
        with Cadical195() as s:
            def amo(xs):
                for a,b in combinations(xs,2): s.add_clause([-a,-b])
            for xs in avail.values():
                s.add_clause(xs)
                amo(xs)
            for u in range(len(two)):
                amo([8*u+c+1 for c in range(8)])
            s.conf_budget(30000)
            status = s.solve_limited()
            if status is True:
                pos = set(s.get_model())
                used = [j for j in surviving if j+1 in pos]
                hits = pinned.copy()
                for j in used: hits.update(cols[j])
                assert hits == dict.fromkeys(range(1024),1)
                assert len({j//8 for j in used})==len(used)==192
                nactive = len(used)
    return status,len(surviving),dict(sorted(hist.items())),nactive

for d in range(1,8):
    alloc = tuple((i,i^d) for i in range(8) if i<(i^d))
    print("identity allocation",alloc,"d",d, test(d,alloc),flush=True)
```
