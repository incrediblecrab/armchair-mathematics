```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
import numpy as np

# First test witnesses using no singletons. A positive minimum on the edge
# core settles every choice of the four singletons and their heights.
E = [p for p in combinations(range(1, 7), 2) if p != (5, 6)]
V = [sum(1 << (i-1) for i in p if i <= 5) for p in E]
fixed = {(1,6), (2,6), (3,6), (4,6), (1,2), (1,5)}
free = [i for i, p in enumerate(E) if p not in fixed]
# Subtract c+u.v from every height; this preserves every projected
# 28-term zero sum's height sum mod 4. The six fixed heights uniquely
# determine c,u: c=h16+h26-h12, ui=hi6-c (i<=4), u5=h15-c-u1.
assert len(free) == 8
print("edge order:", E, "free edges:", [E[i] for i in free])

L = 1 << 14
pop = [m.bit_count() for m in range(L)]
pack = [sum(((m >> i) & 1) << j for j, i in enumerate(free)) for m in range(L)]
coord = [sum(1 << i for i,v in enumerate(V) if (v >> j) & 1) for j in range(5)]
sx = [0] * L
bins = defaultdict(list)
for y in range(L):
    if y:
        bit = y & -y
        sx[y] = sx[y ^ bit] ^ V[bit.bit_length()-1]
    bins[pop[y], sx[y]].append(y)

# x_i=D_i+2Y_i. Its indexed weight is 3 exactly at each edge
# where D_i != Y_i, and 1 at each other edge.
Ds, ids, Ys, weights = [], [], [], []
for d in range(L):
    if pop[d] % 2 or sx[d]:
        continue
    target = sum((((d & c).bit_count() // 2) & 1) << j for j,c in enumerate(coord))
    choices = bins.get(((28-pop[d])//2, target), ())
    if choices:
        j = len(Ds)
        Ds.append(d)
        ids.extend([j] * len(choices))
        Ys.extend(choices)
        weights.extend(3**pop[d ^ y] for y in choices)

I = np.array(ids, dtype=np.intp)
W = np.array(weights, dtype=np.int64)
D8 = np.array([pack[d] for d in Ds], dtype=np.intp)
Y8 = np.array([pack[y] for y in Ys], dtype=np.intp)
pc = np.array(pop[:256], dtype=np.intp)
par = pc[np.arange(256)[:,None] & D8[None,:]] & 1
print("projected D masks, profiles, indexed subtotal:", len(Ds), len(Ys), int(W.sum()))

def avoidance_system(hist):
    if np.any((hist[:,0] > 0) & (hist[:,1] > 0)):
        return "both b for one D", 0
    piv = {}
    for j in np.flatnonzero(hist.sum(axis=1)):
        mask, rhs = int(D8[j]), int(hist[j,0] > 0)
        while mask:
            p = mask.bit_length()-1
            if p not in piv:
                piv[p] = (mask, rhs)
                break
            v, b = piv[p]
            mask ^= v
            rhs ^= b
        else:
            if rhs:
                return "inconsistent rows", 0
    return "consistent", 1 << (8-len(piv))

counts = np.empty((256,256), dtype=np.int64)
status = Counter()
for a in range(256):
    da = pc[D8 & a][I]
    keep = (da & 1) == 0
    # want is the value of D.w that MAKES a zero sum.
    want = ((da >> 1) ^ pc[Y8 & a]) & 1
    hist = np.zeros((len(Ds),2), dtype=np.int64)
    np.add.at(hist, (I[keep], want[keep]), W[keep])
    kind, nsolutions = avoidance_system(hist)
    status[kind] += 1
    counts[a] = hist[np.arange(len(Ds))[None,:], par].sum(axis=1)
    assert np.count_nonzero(counts[a] == 0) == nsolutions

a,w = map(int, np.unravel_index(counts.argmin(), counts.shape))
h = [0]*14
for j,i in enumerate(free):
    h[i] = ((a >> j) & 1) + 2*((w >> j) & 1)
print("low-bit system outcomes:", dict(status))
print("N28 edge-core min, max, number attaining min, number zero:",
      int(counts.min()), int(counts.max()), int((counts == counts.min()).sum()),
      int((counts == 0).sum()))
print("minimizing heights:", h, "compact (a,w):", (a,w))
if counts.min() == 0:
    print("first surviving compact (a,w):", np.argwhere(counts == 0)[:30].tolist())
else:
    for j,y in zip(ids,Ys):
        d = Ds[j]
        x = [((d >> i) & 1) + 2*((y >> i) & 1) for i in range(14)]
        sums = [sum(n*((v >> t) & 1) for n,v in zip(x,V)) for t in range(5)]
        sums.append(sum(n*z for n,z in zip(x,h)))
        if sums[-1] % 4 == 0:
            assert sum(x) == 28 and all(s % 4 == 0 for s in sums)
            print("minimizer witness x, coordinate sums, indexed weight:",
                  x, sums, 3**pop[d ^ y])
            break
    print("labeled full-family assignments covered:", comb(10,4)*4**18)

# Independent indexed group-ring coefficient extraction for the minimizer,
# then for an explicit full length-46 extension with singleton heights zero.
dp = np.zeros((29,) + (4,)*6, dtype=np.int64)
dp[(0,)*7] = 1
def add_term(v, height):
    g = tuple((v >> t) & 1 for t in range(5)) + (height,)
    dp[1:] += np.roll(dp[:-1], g, axis=(1,2,3,4,5,6))
def N(t):
    return int(dp[(t,)+(0,)*6])
for v,z in zip(V,h):
    for _ in range(3):
        add_term(v,z)
assert N(28) == int(counts.min()) and N(4) == 0
lights = [v for v in range(32) if v.bit_count() == 3][:4]
for v in lights:
    add_term(v,0)
print("full extension singleton masks (bit 0=e1):", lights,
      "exact N4, N28:", N(4), N(28))
```
