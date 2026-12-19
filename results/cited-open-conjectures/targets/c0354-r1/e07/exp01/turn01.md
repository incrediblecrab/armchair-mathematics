```python
from math import comb
from itertools import combinations
import numpy as np
import networkx as nx

# Seed masks have arbitrary bits on 28..33, and zeros followed by ones
# on each outer block. A profile stores h_27,...,h_33 and the final rank.
L, R = 27, 33
cuts = np.arange(L, R + 1)
ranks = range(29, 34)
P = 2470802868028531
prod, outsiders = [], []
for a in range(L + 1):
    for z in range(1 << (R - L)):
        h = [a]
        for j in range(R - L):
            h.append(h[-1] + ((z >> j) & 1))
        x = h[30 - L]
        for b in range(62 - R + 1):
            r = h[-1] + b
            d = max(21, r - 10) - x
            row = (a, z, b, tuple(h), r, comb(L, a) * comb(62 - R, b))
            if d <= 0:
                prod.append(row)
            elif r in ranks and d <= 2 and max(2*v-k for v,k in zip(h,cuts)) >= max(12,2*r-50):
                outsiders.append(row)

def arrays(rows):
    return (np.array([t[3] for t in rows], dtype=np.int16),
            np.array([t[4] for t in rows], dtype=np.int16),
            np.array([t[5] for t in rows], dtype=np.int64))
H, r, w = arrays(outsiders)
J, s, v = arrays(prod)
assert int(v.sum()) == P
n = len(w)

def failures(A, ar, B, br):
    bound = np.maximum(12, ar[:,None] + br - 50)
    ok = np.zeros(bound.shape, dtype=bool)
    for j,k in enumerate(cuts):
        ok |= A[:,None,j] + B[:,j] - k >= bound
    return ~ok

F = failures(H,r,J,s)
bad = failures(H,r,H,r)
assert not bad.diagonal().any()
# The two outer zero-then-one runs attain their maximum excess at an
# endpoint. The same endpoints suffice for cone membership. Thus these
# tests work for every individual path in the corresponding profile.
G = r[:,None] == r
for j in range(len(cuts)):
    G &= H[:,None,j] <= H[:,j]
assert G.diagonal().all()

# Collect product paths with identical failure signatures, exactly.
patterns, inv = np.unique(np.packbits(F.T, axis=1), axis=0, return_inverse=True)
weights = np.zeros(len(patterns), dtype=np.int64)
np.add.at(weights, inv, v)
F = np.unpackbits(patterns, axis=1, count=n).T.astype(bool)
use = F.any(axis=0)
F, weights = F[:,use], weights[use]
print("product, seeds, potential outsiders, deletion signatures:", P,n,int(w.sum()),len(weights))
print("seeds by rank:", [(i,int((r==i).sum())) for i in ranks])

def score(ids):
    ids = list(ids)
    assert not bad[np.ix_(ids,ids)].any()
    gain = int(w[G[ids].any(axis=0)].sum())
    loss = int(weights[F[ids].any(axis=0)].sum())
    return gain-loss, gain, loss

def show(name, ids):
    gainloss = score(ids)
    print(name, "seed count", len(ids), "net/add/delete", gainloss,
          "family size", P+gainloss[0], "seeds (a,z,b)", [outsiders[i][:3] for i in ids] if len(ids)<=6 else "(specified by cut)")

# Score every pair; do not filter on individual gains.
gain1, loss1 = G @ w, F @ weights
ga = gain1[:,None]+gain1-(G*w) @ G.T.astype(np.int64)
lo = loss1[:,None]+loss1-(F*weights) @ F.T.astype(np.int64)
net = ga-lo
show("best single", [int(np.argmax(gain1-loss1))])
for name, allowed in [
    ("same rank incomparable", (r[:,None]==r) & ~G & ~G.T),
    ("adjacent ranks", abs(r[:,None]-r)==1)]:
    allowed = np.triu(allowed & ~bad,1)
    ii,jj = np.where(allowed)
    if len(ii):
        t = int(np.argmax(net[ii,jj]))
        print(name, "eligible pairs",len(ii))
        show(name,[ii[t],jj[t]])

# Large joint selections with a shared certificate at a cut other than 30.
for j,k in enumerate(cuts):
    if k==30:
        continue
    ids = np.flatnonzero(H[:,j] >= np.maximum((k+13)//2, r-((50-k)//2)))
    if len(ids):
        show(f"cut {k}, h>=max(ceil((k+12)/2),r-floor((50-k)/2))",ids)

# Stronger than checking particular selections: try matching the weight
# of EVERY possible outsider profile to disjoint product deletions.
# Source-side outsider nodes in a min cut give the most deficient set
# if outsider-outside compatibility is ignored.
D = nx.DiGraph()
source, sink = -1,-2
for i in range(n):
    D.add_edge(source,i,capacity=int(w[i]))
for j,x in enumerate(weights):
    D.add_edge(n+j,sink,capacity=int(x))
inf = int(w.sum())+1
for i in range(n):
    for j in np.flatnonzero(F[i]):
        D.add_edge(i,n+int(j),capacity=inf)
flow,(U,V) = nx.minimum_cut(D,source,sink,flow_func=nx.algorithms.flow.preflow_push)
S = [i for i in range(n) if i in U]
print("joint upper bound on net gain ignoring internal conflicts:", int(w.sum())-flow,
      "exact flow",flow,"network edges",D.number_of_edges(),
      "source-side outsiders",len(S),"incompatible pairs within",int(bad[np.ix_(S,S)].sum())//2)
```
