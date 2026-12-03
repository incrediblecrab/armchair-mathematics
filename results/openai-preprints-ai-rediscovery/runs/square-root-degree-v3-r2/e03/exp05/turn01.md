```python
import itertools as it, math, pickle
from collections import Counter
import numpy as np

cat = {}
xs = [np.arange(1 << n, dtype=np.int32) for n in range(11)]
wt = [np.array([j.bit_count() for j in v.tolist()]) for v in xs]

def add(t, witness):
    n = len(t).bit_length() - 1
    a = np.array(t, dtype=np.int32)
    for i in range(n):
        b = a.reshape(-1, 2, 1 << i)
        b[:, 1, :] -= b[:, 0, :]
    nz = np.flatnonzero(a)
    if not len(nz): return
    d = int(wt[n][nz].max())
    if not d: return
    def sums(idx, shift):
        return tuple(np.bincount(wt[n][idx]-shift, weights=a[idx],
                                 minlength=d+1-shift).astype(int).tolist())
    H = sums(nz, 0)
    D = []
    for i in range(n):
        idx = nz[(nz & (1 << i)) != 0]
        if len(idx):
            D.append(sums(idx, 1))
    key = (d, H, tuple(sorted(D)))
    cat.setdefault(key, witness)

# Four-input truth tables modulo input permutations.
perms = []
for pi in it.permutations(range(4)):
    perms.append([sum(((x >> i) & 1) << pi[i] for i in range(4)) for x in range(16)])
seen = set()
for table in range(65536):
    if table in seen: continue
    ones = [i for i in range(16) if (table >> i) & 1]
    seen.update(sum(1 << pm[i] for i in ones) for pm in perms)
    add((table >> xs[4]) & 1, ("4", table))
print("four-input profiles:", len(cat))

# Bit 0 is z; bits 1..9 are the three cyclic triples.
base = []
for j in range(1024):
    z = j & 1
    B = [(j >> (1 + 3*i)) & 7 for i in range(3)]
    flip = any(B[i] == 7*(1-z) and B[(i+1)%3] not in (0,7) for i in range(3))
    base.append(z ^ int(flip))
base = np.array(base, dtype=np.int32)
# Symbols 0,1 are fixed bits; 2,3 are respectively direct and negated free bits.
triples = list(it.combinations_with_replacement(range(4), 3))
for B in it.product(triples, repeat=3):
    if B > min(B, B[1:]+B[:1], B[2:]+B[:2]): continue
    for z in range(4):
        pat = (z,) + sum(B, ())
        n = sum(v >= 2 for v in pat)
        j = np.full(1 << n, sum((v & 1) << i for i,v in enumerate(pat)), dtype=np.int32)
        k = 0
        for i,v in enumerate(pat):
            if v >= 2:
                j ^= ((xs[n] >> k) & 1) << i
                k += 1
        add(base[j], ("10", "".join(map(str,pat))))
print("combined profiles by degree:", dict(sorted(Counter(k[0] for k in cat).items())))

def ev(c,p):
    return np.polynomial.polynomial.polyval(p,c)
p = np.unique(np.r_[np.arange(1,501)/1000, 2.0**(-np.arange(2,20))])
passers, best = [], {}
for k in cat:
    d,H,D = k
    if len(D) <= d: continue  # Product-measure Bessel/Cauchy bound.
    q = ev(H,p)
    qc = ev((1-H[0],)+tuple(-v for v in H[1:]),p)
    L = sum(abs(ev(c,p)) for c in D)
    R = p*(1-p)*L**2/(d*q*qc)
    idx = R.argmax()
    if R[idx] > 1+1e-10:
        passers.append(k)
        if d not in best or R[idx] > best[d][0]:
            best[d] = (float(R[idx]), float(p[idx]), cat[k], H)
print("sampled passers on (0,1/2] by degree:", dict(sorted(Counter(k[0] for k in passers).items())))
print("best sampled normalized gains:", best)
with open("two_gate_bias_catalog.pkl","wb") as f:
    pickle.dump((cat,passers), f)
```
