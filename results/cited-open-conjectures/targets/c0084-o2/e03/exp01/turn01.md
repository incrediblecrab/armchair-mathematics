```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from functools import cache
import numpy as np

def parts(b):
    return sorted((t[::-1] for t in combinations_with_replacement(range(b+1), 4)),
                  key=lambda p: (L(p), p))

def L(p):
    return sum(a*b for a, b in zip((8, 6, 4, 2), p))

def orbit(p):
    return tuple(sorted(map(abs, p), reverse=True))

@cache
def maxlen(p):
    # Positive finite roots are 2e_i and e_i +/- e_j.
    # The farthest adjacent alcove contributes n if n>0, else 1-n.
    vals = [2*a for a in p] + [p[i]+s*p[j] for i,j in combinations(range(4),2)
                                for s in (-1,1)]
    return sum(n if n > 0 else 1-n for n in vals)

P, B = parts(6), parts(12)
idx, idx2 = ({p:i for i,p in enumerate(ps)} for ps in (P,B))
A, A2 = (np.cumsum(ps, axis=1) for ps in (P,B))
le = (A[:,None,:] <= A[None,:,:]).all(axis=2)
le2 = (A2[:,None,:] <= 2*A[None,:,:]).all(axis=2)
dirs = [tuple(int(h == i) for h in range(4)) for i in range(4)]
dirs += [tuple(int(h == i)+s*int(h == j) for h in range(4))
         for i,j in combinations(range(4),2) for s in (-1,1)]

N = len(P)
C = np.zeros((N,N), dtype=np.int64)
down = np.zeros_like(C)
H = np.zeros((N,len(B)), dtype=np.int64)
neighbors = [[] for _ in P]
for i,mu in enumerate(P):
    x = tuple(-a for a in mu)  # antidominant point of the double-coset maximum
    lx = maxlen(x)
    assert lx == L(mu)+16
    for v in dirs:
        for j in range(-24,25):
            if not j:
                continue
            b = tuple(2*a+j*h for a,h in zip(x,v))
            shape = orbit(b)
            if shape[0] > 12:
                continue
            if j % 2:
                H[i,idx2[shape]] += 1
            else:
                y = tuple(a//2 for a in b)
                k = idx[tuple(a//2 for a in shape)]
                ly = maxlen(y)
                assert ly != lx
                C[i,k] += 1
                down[i,k] += int(ly < lx)
                neighbors[i].append((y,k,ly))
    assert len({y for y,k,ly in neighbors[i]}) == len(neighbors[i])

D = C @ le.astype(np.int64)
lengths = np.array([L(p) for p in P])
Q = D - lengths[None,:]
assert np.all(Q[le] >= 0) and np.all(Q.diagonal() == 0)
assert np.all((down @ le.astype(np.int64) == lengths[:,None])[le])

# H counts odd half-steps. Together with D integer steps they count
# twice the continuous chord length, since all endpoints lie on the half-grid.
cont2 = D + H @ le2.astype(np.int64)
loss2 = cont2 - 2*D
assert np.all(loss2[le] % 2 == 0)
assert np.all((loss2[le] >= 0) & (loss2[le] <= 24))

stats, detectors, covers, rise_sizes = Counter(), Counter(), Counter(), Counter()
bands = {b:Counter() for b in range(7)}
best = rise_example = None
best_key = None
for t,lam in enumerate(P):
    q, c, ok = Q[:,t], cont2[:,t], le[:,t]
    pair = le & ok[None,:]  # mu <= nu <= lambda
    assert not np.any(pair & (c[:,None] < c[None,:]))
    rise = pair & (q[:,None] < q[None,:])
    ii,jj = np.where(rise)
    rise_sizes.update(map(int, q[jj]-q[ii]))
    if rise_example is None and len(ii):
        i,j = int(ii[0]),int(jj[0])
        rise_example = (lam,P[i],P[j],int(q[i]),int(q[j]),
                        int(loss2[i,t]//2),int(loss2[j,t]//2))
    zp = rise & (q[:,None] == 0)
    sources = np.flatnonzero(zp.any(axis=1))
    row = Counter(tops=1, admissible=int(ok.sum()), zeros=int(((q==0)&ok).sum()),
                  positives=int(((q>0)&ok).sum()), comparable=int(pair.sum()),
                  rises=len(ii), zero_to_positive_pairs=int(zp.sum()),
                  sources=len(sources), tops_with_source=int(bool(len(sources))))
    for i in sources:
        lx = L(P[i])+16
        ups = [(y,P[k],ly,int(q[k])) for y,k,ly in neighbors[i] if ok[k] and ly>lx]
        pos = [a for a in ups if a[3] > 0]
        ncover = sum(ly == lx+1 for y,shape,ly,defect in pos)
        detectors[len(pos)] += 1
        covers[ncover] += 1
        row["failures"] += int(not pos)
        j = int(np.flatnonzero(zp[i])[0])
        key = (len(pos),L(lam),lam,L(P[i]),P[i])
        if best_key is None or key < best_key:
            best_key = key
            best = dict(lam=lam,mu=P[i],nu=P[j],L=L(lam),source_length=lx,
                        D_mu=int(D[i,t]),D_nu=int(D[j,t]),
                        half_chords_mu=int(loss2[i,t]//2),half_chords_nu=int(loss2[j,t]//2),
                        upward_defects=dict(sorted(Counter(a[3] for a in ups).items())),
                        positive_neighbors=sorted(pos),upward_if_failure=sorted(ups) if not pos else [])
    bands[lam[0]].update(row)
    stats.update(row)

print("totals", dict(stats))
print("by lambda1: tops, rises, zero-to-positive triples, distinct (lambda,mu) sources, failures")
for b,r in bands.items():
    print(b, *(r[k] for k in ("tops","rises","zero_to_positive_pairs","sources","failures")))
print("strict degree rise size -> triples", sorted(rise_sizes.items()))
print("positive upward cosets -> sources", sorted(detectors.items()))
print("positive length-one upward cosets -> sources", sorted(covers.items()))
print("first rise (lambda,mu,nu,q_mu,q_nu,half_chords_mu,half_chords_nu)", rise_example)
print("fewest-detector source", best)
```
