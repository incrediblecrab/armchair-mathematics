```python
from itertools import combinations
from math import comb
import numpy as np

n = 17
profiles = [(9,)*a + (4,)*b + (1,)*c + (0,)*(n-a-b-c)
            for a in range(1, n-1)
            for b in range(1, n-a)
            for c in range(1, n-a-b+1)]
assert len(profiles) == len(set(profiles)) == 680

def reachable(weights):
    b = 1
    for x in weights:
        b |= b << x
    return b

def lower_half(b, total):
    return (b & ((1 << (total//2 + 1)) - 1)).bit_length() - 1

def scores(w):
    s = np.zeros(1 << n, dtype=np.int16)
    for k, x in enumerate(w):
        j = 1 << k
        np.add(s[:j], x, out=s[j:2*j])
    return s

def pack(f):
    return int.from_bytes(np.packbits(f, bitorder="little").tobytes(), "little")

L, R, L0, R0, meta, effective = [], [], [], [], [], []
for w in profiles:
    H, r = sum(w[:2]), sum(w[2:])
    b = reachable(w[2:])
    d = lower_half(b, r)
    t, t0 = H+d+1, H+r//2+1

    # Independently maximize the smaller score over every choice of two common bits.
    # An intersection of size <2 can be extended to size 2 without lowering a score.
    worst = 0
    for x, y in set(combinations(w, 2)):
        rem = list(w)
        rem.remove(x)
        rem.remove(y)
        worst = max(worst, x+y+lower_half(reachable(rem), sum(rem)))
    assert worst == t-1

    s = scores(w)
    u = scores(w[::-1])[::-1]  # entry F scores its complement under reversed weights
    f = s >= t
    L.append(pack(f))
    R.append(pack(u >= t))
    L0.append(L[-1] if t == t0 else pack(s >= t0))
    R0.append(R[-1] if t == t0 else pack(u >= t0))
    flags = []
    for k in range(n):
        slices = f.reshape(-1, 2, 1 << k)
        flags.append(bool(np.any(slices[:, 0] != slices[:, 1])))
    e = sum(flags)
    assert e > 0 and flags == [True]*e + [False]*(n-e)
    effective.append(e)
    meta.append((H, r, d, t, t0, b))

def counts(left, right):
    m = len(left)
    return np.fromiter(((x & y).bit_count() for x in left for y in right),
                       dtype=np.int32, count=m*m).reshape(m, m)

C = counts(L, R)
C0 = counts(L0, R0)
assert np.array_equal(C, C.T) and np.all(C >= C0)

def K(m):
    r = (m-3)//2
    return 2**(m-3-2*r)*sum(comb(3+2*r, j) for j in range(r+1))

products = [K(k)*K(n-k) for k in range(3, n-2)]
M = max(products)
print("product sizes for k=3,...,14:", products)
print("ordered pairs:", C.size, "strict wins:", int((C > M).sum()),
      "ties:", int((C == M).sum()), "top distinct counts:", np.unique(C)[-10:][::-1].tolist())

W = np.array(profiles)
idx = np.arange(len(W))
def shared(lengths):
    a = np.array(lengths)
    o = np.maximum(0, a[:, None]+a[None, :]-n)
    varies = W[idx[:, None], n-a[None, :]] != W[idx, a-1][:, None]
    return o, (o >= 2) & (varies | varies.T)

nom, nomvar = shared(np.count_nonzero(W, axis=1))
eff, effvar = shared(effective)
changed = C > C0
print("profiles with d < floor(r/2):", sum(d < r//2 for H,r,d,t,t0,b in meta),
      "profiles admitting extra masks:", sum(x != y for x,y in zip(L,L0)))
print("naive maximum:", int(C0.max()), "pairs enlarged:", int(changed.sum()),
      "largest gain:", int((C-C0).max()))
print("maximum by number of jointly influential coordinates:",
      [(int(k), int(C[eff == k].max())) for k in np.unique(eff)])

picked = set()
for label, mask in [
    ("all", np.ones_like(C, dtype=bool)),
    ("positive overlap, weights vary along overlap", nomvar),
    ("at least one jointly influential coordinate", eff > 0),
    ("weights vary along jointly influential overlap", effvar),
    ("improved by attainable-sum gap", changed),
    ("varying influential overlap and gap gain", effvar & changed)
]:
    if not mask.any():
        print(label, "no pairs")
        continue
    best = int(C[mask].max())
    wins = np.argwhere(mask & (C == best))
    i, j = map(int, wins[0])
    picked.add((i, j))
    print(label, "pairs", int(mask.sum()), "max", best, "multiplicity", len(wins),
          "deficit", M-best, "first indices", (i,j))

def polynomial_count(w, v, t, u):
    P = np.zeros((sum(w)+1, sum(v)+1), dtype=np.int64)
    P[0, 0] = 1
    for x, y in zip(w, v):
        Q = np.zeros_like(P)
        Q[x:, :] += P[:P.shape[0]-x, :]
        Q[:, y:] += P[:, :P.shape[1]-y]
        P = Q
    assert P.sum() == 1 << n
    return int(P[t:, u:].sum())

for i, j in sorted(picked):
    w, v = profiles[i], profiles[j][::-1]
    result = polynomial_count(w, v, meta[i][3], meta[j][3])
    assert result == C[i,j]
    print("witness", (i,j), "counts (#9,#4,#1,#0) in w and v:",
          [tuple(a.count(x) for x in (9,4,1,0)) for a in (w,v)],
          "exact count", result, "naive count", int(C0[i,j]),
          "nominal/effective overlap", (int(nom[i,j]), int(eff[i,j])))
    for k in (i,j):
        H,r,d,t,t0,b = meta[k]
        print("  H,R,d,T:", (H,r,d,t), "attainable residual sums:",
              [s for s in range(r+1) if b >> s & 1])
```
