```python
from itertools import combinations
from collections import Counter
import numpy as np

def gates(t):
    return (t, 3 + (t + 1) % 3, 3 + (t + 2) % 3)

def lift(t, j):
    return gates(t)[j] if j < 3 else 6 + 3*t + j - 3

# Local labels 0,1,2 are gateways; 3+i is opposite gateway i.
L = tuple((u, v) for u in range(6) for v in range(6)
          if max(u, v) >= 3 and u % 3 != v % 3)
def patterns():
    for m in range(4):
        for missing in combinations(L, m):
            used = [v for e in missing for v in e if v >= 3]
            if len(used) == len(set(used)):
                yield missing
assert len(L) == 18

# Low 12 bits independently select the 12 directed mixed-sign arcs.
# Bits 12 and 13 choose the handedness of the positive and negative cycles.
ids = np.arange(1 << 14, dtype=np.int32)
C = {}
for b, (u, v) in enumerate((u, v) for u in range(6) for v in range(6)
                            if u//3 != v//3 and u%3 != v%3):
    C[u, v] = ((ids >> b) & 1).astype(bool)
for s in (0, 1):
    hand = ((ids >> (12+s)) & 1).astype(bool)
    for i in range(3):
        u, v = 3*s+i, 3*s+(i+1)%3
        C[u, v], C[v, u] = ~hand, hand
co = np.stack([sum(a.astype(np.int8) for (x,y),a in C.items() if x == u)
               for u in range(6)], axis=1)
ci = np.stack([sum(a.astype(np.int8) for (x,y),a in C.items() if y == u)
               for u in range(6)], axis=1)

def forest(edges):
    parent = list(range(30))
    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for u,v in edges:
        a,b = root(u),root(15+v)
        if a == b:
            return False
        parent[a] = b
    return True

def record(hist, values):
    for i,n in enumerate(np.bincount(values.astype(int))):
        if n:
            hist[i] += int(n)

tot = Counter()
gate_degree, gate_forest, excess = Counter(), Counter(), Counter()
samples = []
for missing in patterns():
    tot["patterns"] += 1
    loc = set(L).difference(missing)
    A = [(lift(t,u),lift(t,v)) for t in range(3) for u,v in sorted(loc)]
    unique = []
    for t in range(3):
        for g in gates(t):
            for side in (0, 1):
                es = [e for e in A if e[side] == g and
                      6+3*t <= e[1-side] < 9+3*t]
                if len(es) == 1:
                    unique.extend(es)
    lo = np.bincount([u for u,v in A], minlength=15)
    li = np.bincount([v for u,v in A], minlength=15)
    do, di = co + lo[:6], ci + li[:6]
    ok = ((do >= 3) & (di >= 3) & ((do > 3) | (di > 3))).all(axis=1)
    assert all(min(lo[v],li[v]) >= 3 and max(lo[v],li[v]) > 3
               for v in range(6,15))
    O, I = do > 3, di > 3
    def local_heavy(u,v):
        return ((O[:,u] if u < 6 else lo[u] > 3) &
                (I[:,v] if v < 6 else li[v] > 3))
    h, g = (np.zeros(len(ids), dtype=np.int16) for _ in range(2))
    for u,v in A:
        h += local_heavy(u,v)
    for u,v in unique:
        g += local_heavy(u,v)
    for (u,v),a in C.items():
        h += a & O[:,u] & I[:,v]
    rs = O.sum(axis=1) + I.sum(axis=1) + (lo[6:] > 3).sum() + (li[6:] > 3).sum()
    delta = h - rs + 1
    tot["labeled"] += len(ids)
    tot["degree"] += int(ok.sum())
    record(gate_degree, g[ok])
    vals, ns = np.unique(delta[ok], return_counts=True)
    excess.update({int(v):int(n) for v,n in zip(vals,ns)})
    passing = np.flatnonzero(ok & (delta <= 0))
    tot["forest_edge_bound"] += len(passing)
    for j in passing:
        highout = list(O[j]) + list(lo[6:] > 3)
        highin = list(I[j]) + list(li[6:] > 3)
        heavy = [(u,v) for u,v in A if highout[u] and highin[v]]
        heavy.extend((u,v) for (u,v),a in C.items()
                     if a[j] and highout[u] and highin[v])
        assert len(heavy) == h[j]
        if forest(heavy):
            tot["heavy_forest"] += 1
            gate_forest[int(g[j])] += 1
            if len(samples) < 5:
                samples.append((missing, int(j), len(heavy), int(g[j])))
print("stage counts:", {s:tot[s] for s in
      ("patterns","labeled","degree","forest_edge_bound","heavy_forest")})
print("heavy arcs certified by unique whole-lobe entry/exit, degree screen:",
      sorted(gate_degree.items()))
print("same histogram after exact forest screen:", sorted(gate_forest.items()))
print("h-(r+s-1), smallest eight values and multiplicities:", sorted(excess.items())[:8])
print("first forest survivors (missing local arcs, core ID, h, whole-lobe witnesses):", samples)
```
