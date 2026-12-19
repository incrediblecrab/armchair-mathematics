```python
from itertools import combinations_with_replacement
from functools import lru_cache
from collections import Counter
from math import comb
import hashlib, tempfile
import numpy as np

# Every pair of distinct points of one parity has exactly one F7 direction.
# Thus some direction has at least ceil(sum_a binom(n_a,2)/8) collisions.
# Exhaust the possible cell-size shapes in such a direction, ignoring the
# seven cell labels only when a certificate works for EVERY labeling.
shapes = sorted((c for c in combinations_with_replacement(range(8), 7)
                 if sum(c) <= 29), key=lambda c: (sum(c), c))
index = {c:i for i,c in enumerate(shapes)}
C = np.array(shapes, dtype=np.int16)
sizes = C.sum(axis=1)
ids = [np.flatnonzero(sizes == n) for n in range(30)]
coll = (C*(C-1)//2).sum(axis=1)
support = (C > 0).sum(axis=1)

# F[i,j,r] certifies at least 1+F different F7 sums in parity fiber i,
# using j points and guaranteeing within-cell slack >= r. Widths cap at 6.
# -32 means no certificate, not impossibility.
F = np.full((len(C),15,7), -32, dtype=np.int8)
for i,c in enumerate(shapes):
    # Split the multiset of quotient labels into nested layers, each with
    # distinct labels. Picking k of e in one layer gives width k(e-k).
    # Its successive width increments decrease, so sorting all increments
    # gives the best total for EVERY selected size simultaneously.
    marginal = []
    for z in range(1,8):
        e = sum(m >= z for m in c)
        marginal.extend(e-1-2*k for k in range(e))
    widths = np.minimum(6,np.cumsum([0]+sorted(marginal,reverse=True)))
    jmax = min(14,sum(c))
    F[i,:jmax+1,0] = widths[:jmax+1]
    # Reserve one selected and one unselected point in a cell of size m.
    # (k+1)(m-1-k) = k(m-2-k) + m-1. Thus this earns m-1 slack,
    # shifts the length by one and merely translates the quotient sums.
    for m in sorted(set(c)-{0,1}):
        cc = list(c)
        cc[cc.index(m)] -= 2
        child = index[tuple(sorted(cc))]
        for r in range(1,7):
            np.maximum(F[i,1:,r], F[child,:14,max(0,r-m+1)],
                       out=F[i,1:,r])

@lru_cache(None)
def pairs(u,v):
    a,b = np.meshgrid(ids[u],ids[v],indexing="ij")
    ok = a<=b if u==v else np.ones(a.shape,dtype=bool)
    a,b = a[ok],b[ok]
    X,Y = F[a],F[b]
    # H[:,i,p,r] is the certified width from these two fibers, using 2i
    # points, both counts of parity p, with total slack at least r.
    H = np.full((len(a),8,2,7),-32,dtype=np.int8)
    for j in range(min(14,u)+1):
        for k in range(j%2,min(14-j,v)+1,2):
            h = H[:,(j+k)//2,j%2,:]
            for r in range(7):
                w = X[:,j,r,None] + Y[:,k,:7-r]
                np.maximum(h[:,r:], w, out=h[:,r:])
    np.clip(H,-32,6,out=H)
    return a,b,H

# For even length the four parity-fiber counts must be all even or all odd.
# Joining two pair tables therefore enforces both length and zero F2^2 sum.
# A total certified width >=6 forces the required F7 quotient sum,
# independently of all actual cell labels. Slack >=6 then fills the lift.
stats = Counter()
by_support = Counter()
by_profile = {}
residual = {}
for P in combinations_with_replacement(range(30),4):
    if sum(P)!=29:
        continue
    bound = (sum(comb(n,2) for n in P)+7)//8
    a,b,H = pairs(*P[:2])
    c,d,J = pairs(*P[2:])
    ok = ((coll[a]+coll[b])[:,None] + (coll[c]+coll[d])[None,:] >= bound)
    if P[1]==P[2]:
        ok &= b[:,None]<=c[None,:]
    stats["high-collision shapes"] += int(ok.sum())
    h = (support[a]+support[b])[:,None] + (support[c]+support[d])[None,:]
    stats["covered by prior 5/6-cell cuts"] += int((ok & (h<=6)).sum())
    ok &= h>=7
    before = int(ok.sum())
    for i in sorted(range(8),key=lambda i: abs(2*i-(P[0]+P[1])/2)):
        if not ok.any():
            break
        for p in (0,1):
            for r in (3,0,6,2,4,1,5):
                x,y = H[:,i,p,r],J[:,7-i,p,6-r]
                if int(x.max())+int(y.max())>=6:
                    ok &= x[:,None]+y[None,:] < 6
    m = int(ok.sum())
    stats["covered by label-independent cuts"] += before-m
    if m:
        row,col = np.nonzero(ok)
        residual["_".join(map(str,P))] = np.column_stack(
            (a[row],b[row],c[col],d[col])).astype(np.uint16)
        by_profile[P] = m
        by_support.update(dict(zip(*[z.tolist() for z in np.unique(h[ok],return_counts=True)])))
    stats["unresolved shapes"] += m
    stats["profiles"] += 1
    stats["profiles completely covered"] += int(m==0)

with tempfile.NamedTemporaryFile(prefix="projection14-shapes-",suffix=".npz",
                                 delete=False) as f:
    np.savez_compressed(f,C=C,F=F,**residual)
    path=f.name
with open(path,"rb") as f:
    digest=hashlib.file_digest(f,"sha256").hexdigest()
print("Counts are sorted capacity-shape tuples, NOT labelled placements:",dict(stats))
print("Unresolved by total occupied cells:",sorted(by_support.items()))
print("Unresolved by sorted parity profile:",sorted(by_profile.items()))
print("Replay: shape index C, reserve/layer cut tables F, residual tuples by profile:",
      path,digest)
```
