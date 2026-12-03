```python
from itertools import product, combinations
from math import comb
import numpy as np

q, K = 4, 12
vec = np.array(list(product(range(q), repeat=3)), dtype=np.int16)
par = (vec % 2) @ np.array([4, 2, 1])
cols = np.array(list(combinations(range(len(vec)), 3)))
p = par[cols]
ok = ((p != 0).all(1) & (p[:,0] != p[:,1]) & (p[:,0] != p[:,2]) &
      (p[:,1] != p[:,2]) & ((p[:,0] ^ p[:,1] ^ p[:,2]) != 0))
As = vec[cols[ok]].transpose(0, 2, 1)
assert len(As) * 6 == 86016  # permuting the three columns preserves V

y = vec
ys = y.sum(1)
binom = np.array([1, 3, 3, 1], dtype=np.int64)
wy = binom[y].prod(1)
e = np.eye(3, dtype=np.int16)
z = np.zeros(3, dtype=np.int16)
t = 2*e[0]
U = [(1,z)] + [(0,v) for v in e] * 3 + [(1,e.sum(0))]
def key(b,v):
    return ((b % 2)*64 + (v % 4) @ np.array([16,4,1])).astype(int)

usingle = np.zeros(128, dtype=bool)
upair = usingle.copy()
for b,v in U:
    usingle[key(b,v)] = True
for (b,v),(c,w) in combinations(U,2):
    upair[key(b+c,v+w)] = True

totals, exchanges, bare_even, bare_any = [], [], [], []
for A in np.array_split(As, 56):
    B = len(A)
    vclose = (t + A.sum(2)) % q
    vtypes = [np.broadcast_to(t, (B,3)), *A.transpose(2,0,1), vclose]
    vb = [1,1,1,1,0]
    hit = np.zeros(B, dtype=bool)
    for i,vi in enumerate(vtypes):
        hit |= upair[key(vb[i],vi)]
        for j in range(i,5):
            if i != j or i in (1,2,3):
                hit |= usingle[key(vb[i]+vb[j],vi+vtypes[j])]
    exchanges.extend(hit)

    ay = np.einsum('bij,sj->bsi', A, y)
    N = np.zeros(B, dtype=np.int64)
    for h,cu,f,cv in product(range(2), repeat=4):
        # Marked terms in order: h, close(U), f0, close(V).
        w = cu*e.sum(0) + f*t + cv*vclose
        x = (-ay - w[:,None,:]) % q
        length_ok = (x.sum(2) + ys + h+cu+f+cv == K)
        good = length_ok & ((ys+h+cu+f) % 2 == 0)
        if h+cu+f+cv == 0:
            bare_even.extend(good.any(1))
            bare_any.extend(length_ok.any(1))
        N += (good * wy * binom[x].prod(2)).sum(1)
    totals.extend(N)

N = np.array(totals)
ix = int(N.argmin())
A = As[ix]
print("ordered matrices:", len(N)*6, "with exchange:", 6*sum(map(int,exchanges)))
print("N12=0:", 6*int((N==0).sum()), "min:", N.min(),
      "attain min:", 6*int((N==N.min()).sum()), "max:", N.max())
print("matrices without an unmarked witness, parity required / ignored:",
      6*(len(N)-sum(map(int,bare_even))), 6*(len(N)-sum(map(int,bare_any))))
print("minimizing A (rows):", A.tolist())

# Independent indexed-subsequence recurrence for the reported extremizer.
V = [(1,t)] + [(1,v) for v in A.T]*3 + [(0,(t+A.sum(1))%q)]
dp = np.zeros((K+1,2,q,q,q), dtype=np.int64)
dp[0,0,0,0,0] = 1
for b,v in U+V:
    dp[1:] += np.roll(dp[:-1], (int(b),*map(int,v)), axis=(1,2,3,4))
assert dp[K].sum() == comb(22,K) and dp[K,0,0,0,0] == N[ix]
print("direct DP: N12 =", dp[K,0,0,0,0], "of", dp[K].sum(), "indexed subsets")
```
