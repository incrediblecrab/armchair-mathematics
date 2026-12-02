```python
from itertools import product, permutations
from collections import Counter
import numpy as np

# Certify whole weight-order cones for anti-C9, not just individual blow-ups.
k = 9
I = np.eye(k, dtype=np.int16)
A = np.roll(I, 1, axis=1) + np.roll(I, -1, axis=1)
H = I + A
J = np.ones_like(I)
base = 12*H - 3*J  # 16 times the target (3/4)D
forms = [8*H + 4*I - 3*J]
labels = ["incidence"]
for z in product(range(3), repeat=k):
    if 2 not in z or any(z[i-1]+z[i] > 2 for i in range(k)):
        continue
    if any(z[i-1]+z[i] < 2 and z[i]+z[(i+1)%k] < 2 for i in range(k)):
        continue
    # P = I + adjacency with edge weights z_i/2 is diagonally dominant
    # PSD. H-P is a weighted bipartite graph because one cycle edge is
    # removed. After congruence by sqrt(W), its negative energy is exactly
    # sum_i (1-z_i/2)^2 w_i w_{i+1}, an upper bound by eigenvalue monotonicity.
    Q = base.copy()
    for i, zi in enumerate(z):
        j = (i+1) % k
        Q[i,j] -= 2*(2-zi)**2
        Q[j,i] = Q[i,j]
    forms.append(Q)
    labels.append(''.join(map(str,z)))
forms = np.array(forms)
bits = np.array([[(s >> i) & 1 for i in range(k)] for s in range(1<<k)],
                dtype=np.int16)
# w = sum_j delta_j 1_{S_j}, where delta_j >= 0 and S_j are order prefixes.
# For each nested pair, precompute a bit mask of forms with nonnegative
# mixed coefficient. One common form for all pairs certifies the whole cone.
tab = (bits @ forms) @ bits.T
valid = {}
for b in range(1,1<<k,2):
    a = b
    while a:
        if a & 1:
            valid[a,b] = sum(1 << int(j) for j in np.flatnonzero(tab[:,a,b] >= 0))
        a = (a-1) & b
allmask = (1 << len(forms))-1
stats = Counter()
failed = []
for p in permutations(range(1,9)):
    if p[0] > 4:
        continue
    order = (0,) + p
    chain = []
    mask = allmask
    s = 0
    for i in order:
        s |= 1 << i
        chain.append(s)
        for a in chain:
            mask &= valid[a,s]
        if not mask:
            break
    if mask:
        stats["certified"] += 1
        stats["incidence alone works"] += mask & 1
    else:
        stats["unresolved"] += 1
        stats["first empty at prefix "+str(len(chain))] += 1
        if len(failed)<8:
            failed.append(order)
print("forms:",len(forms),"dihedral order chambers:",dict(stats))
print("first unresolved descending orders:",failed)

# If a chamber fails the single-form coefficient test, determine whether
# there is an actual point where even the best of these upper bounds fails.
# Strict negativity here is an EXACT obstruction to this certificate library
# only, never to the proposed spectral inequality.
rng = np.random.default_rng(20261203)
deficits = []
for order in failed:
    best = None
    for batch in range(12):
        gaps = rng.integers(0,8,(128,k))**3
        w = np.zeros_like(gaps)
        w[:,order] = np.cumsum(gaps[:,::-1],axis=1)[:,::-1]
        Qw = w @ forms.astype(np.int64)
        slack16 = np.max(np.sum(Qw*w[None,:,:],axis=2),axis=0)
        n = w.sum(axis=1)
        good = (n>0) & (16*np.sum((w@(J-H))*w,axis=1) > 9*n*n)
        for idx in np.flatnonzero(good & (slack16 < 0)):
            rec = (int(slack16[idx]),w[idx].tolist(),int(n[idx]))
            if best is None or rec[0]*best[2]**2 < best[0]*rec[2]**2:
                best = rec
    if best:
        deficits.append(best)
print("dense exact failures of library, (16*best slack, weights, n):",deficits[:4])
```
