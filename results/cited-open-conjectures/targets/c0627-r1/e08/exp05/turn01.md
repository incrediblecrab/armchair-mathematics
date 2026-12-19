```python
from itertools import product, combinations
from functools import cache
from math import comb, prod
import numpy as np
import networkx as nx

# Bit order: 00,01,02,10,11,12,20,21,22,33,34,43,44.
# Start with x=0. Round all seven 15s down to 11.
A = np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)])
B = np.array([(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,4,8)])
ALL = (1 << 13) - 1
limits = (33,33,33,22,22)

def margins(residues, labels):
    out = []
    for t in range(16):
        ranges = [range(a % 16, u+1, 16) for a,u in zip(residues(t), limits)]
        for v in product(*ranges):
            if sum(v) == 96:
                assert not np.any((v @ labels) % 16)
                out.append(v)
    return out

R = margins(lambda t: (-t,t,t,t,-2*t), A)
C = margins(lambda t: (12*t,-t,-4*t,-8*t,t), B)

# For each local mask, caps are 11 on its bits and 7 elsewhere.
# Integral flow exists iff every row subset I can send its full supply:
# sum r[I] <= sum_j min(c[j], sum_{i in I} cap[i,j]).
cuts = {}
for n in (2,3):
    masks = np.arange(1 << (n*n))[:,None]
    caps = (7 + 4*((masks >> np.arange(n*n)) & 1)).reshape(-1,n,n)
    cuts[n] = []
    for bits in range(1,1 << n):
        I = [i for i in range(n) if bits >> i & 1]
        cuts[n].append((I, caps[:,I,:].sum(axis=1)))

@cache
def feasible(n, r, c):
    ok = np.ones(1 << (n*n), dtype=bool)
    for I, capsum in cuts[n]:
        ok &= np.minimum(capsum,c).sum(axis=1) >= sum(r[i] for i in I)
    return np.flatnonzero(ok)

which = np.full(1 << 13, -1, dtype=int)
pairs = []
for r,c in product(R,C):
    if sum(r[:3]) != sum(c[:3]):
        continue
    a = feasible(3,r[:3],c[:3])
    b = feasible(2,r[3:],c[3:])
    which[a[None,:] | (b[:,None] << 9)] = len(pairs)
    pairs.append((r,c))

good = which >= 0
weak = [(1<<i) | (1<<j) for i,j in combinations(range(13),2)]
hits = {w for w in weak if good[ALL ^ w]}
print("x=0, rounded caps: weak pairs closed", len(hits), "of", len(weak))
print("unclosed weak masks:", sorted(set(weak)-hits))

# Extract a short certificate bank. Three disjoint required-11 masks,
# if available, suffice because two weak cells cannot hit all three.
mins = sorted((m for m in range(1 << 13) if good[m] and
               not any(good[m ^ (1<<i)] for i in range(13) if m >> i & 1)),
              key=lambda m: (m.bit_count(),m))
bank = []
for a,b in combinations(mins,2):
    if not (a & b) and good[ALL ^ (a|b)]:
        c = next(m for m in mins if not m & (a|b))
        bank = [a,b,c]
        break
if not bank:
    todo = hits.copy()
    while todo:
        m = max(mins, key=lambda h: sum(not (h&w) for w in todo))
        bank.append(m)
        todo = {w for w in todo if w&m}
print("minimal feasible masks:", len(mins), "certificate bank size:", len(bank))

def flow(n,r,c,mask):
    G = nx.DiGraph()
    s,t = 2*n,2*n+1
    for i in range(n):
        G.add_edge(s,i,capacity=r[i])
        G.add_edge(n+i,t,capacity=c[i])
        for j in range(n):
            G.add_edge(i,n+j,capacity=7+4*((mask >> (i*n+j)) & 1))
    value,f = nx.maximum_flow(G,s,t)
    assert value == sum(r) == sum(c)
    return [f[i][n+j] for i in range(n) for j in range(n)]

profiles = []
for m in bank:
    r,c = pairs[which[m]]
    x = flow(3,r[:3],c[:3],m & 511) + flow(2,r[3:],c[3:],m >> 9)
    X = np.zeros((5,5),dtype=int)
    X[:3,:3] = np.reshape(x[:9],(3,3))
    X[3:,3:] = np.reshape(x[9:],(2,2))
    sums = np.r_[X.sum(axis=1) @ A, X.sum(axis=0) @ B]
    assert sum(x) == 96 and not np.any(sums % 16)
    assert all(0 <= v <= 7+4*((m>>i)&1) for i,v in enumerate(x))
    profiles.append(tuple(x))
    print("required-11 bits:", [i for i in range(13) if m>>i&1],
          "profile:", x, "coordinate sums:", sums.tolist())
assert len(set(profiles)) == len(profiles)

# Check the actual placements and count just the indexed subsequences
# from the printed profiles, not the full group-ring coefficient.
placements = closed = 0
least = None
for low in combinations(range(13),2):
    for mid in combinations([i for i in range(13) if i not in low],4):
        M = tuple(7 if i in low else 11 if i in mid else 15 for i in range(13))
        assert sum(M) + 7+7+3+3+3 == 186
        subtotal = sum(prod(comb(u,v) for u,v in zip(M,x)) for x in profiles)
        placements += 1
        closed += int(subtotal > 0)
        least = subtotal if least is None else min(least,subtotal)
print("fixed bridge caps: actual placements", placements, "closed", closed)
print("minimum indexed subtotal from this bank:", least)
print("closed placement/odd-height combinations:", closed * 8**5)
```
