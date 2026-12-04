```python
from collections import Counter, defaultdict
from itertools import product
from math import comb
import numpy as np

n, N = 8224, 8221

def diff(r):
    return [(-1)**(r-j) * comb(r, j) for j in range(r+1)]

def columns(r):
    c = diff(r)
    return np.array([[c[i-t] if 0 <= i-t <= r else 0 for t in range(4)]
                     for i in range(r+4)], dtype=np.int64)

def subset_rows(cols):
    a = np.zeros((1, 4), dtype=np.int64)
    for c in cols:
        a = np.concatenate((a, a+c))
    return a

def keys(rows, p):
    return (rows % p) @ np.array([1, p, p*p, p**3], dtype=np.int64)

def pick(positions, mask):
    return [k for j, k in enumerate(positions) if (mask >> j) & 1]

# Normalize F(0)=0. The mod-8221 equalities determine the last four bits.
seeds = []
for tail in product(range(2), repeat=5):
    lo = (0,) + tail
    for head in product(range(2), repeat=2):
        hi = head + lo[:4]  # weights 8219,...,8224
        g = [u-v for u, v in zip(hi, lo)]
        if any(g[t]-2*g[t+1]+g[t+2] for t in range(4)):
            continue
        if lo[:3] == hi[3:]:  # Boolean triples force the middle bits to equal lo[:3].
            seeds.append((lo, hi, lo[:3]))
assert seeds == [((0,)*6, (0,)*6, (0,)*3)]

# |D^12 h| <= 4096 < 8209. Enumerate all allowed first 12 entries;
# each of the four exact equations determines one more entry.
hs = []
c = diff(12)
for initial in product(*([(0, 1)]*6 + [(-1, 0, 1)]*4 + [(-1, 0)]*2)):
    h = list(initial)
    for t in range(4):
        x = -sum(c[j]*h[t+j] for j in range(12))
        if x not in (-1, 0):
            break
        h.append(x)
    else:
        hs.append(tuple(h))
assert hs == [(0,)*16]
print("Normalized seeds:", len(seeds), "surviving h:", hs, flush=True)

# Check the sparse modular rows against every actual signed binomial coefficient.
for p in (2053, 4099):
    q, r = divmod(N, p)
    cq, cr = diff(q), diff(r)
    a = 1
    for k in range(N+1):
        j, i = divmod(k, p)
        sparse = cq[j]*cr[i] if i <= r else 0
        assert ((-1)**(N-k)*a - sparse) % p == 0
        a = a*(N-k)//(k+1)

p = 2053
W = columns(9)
mi = [0, 1, 2, 3, 4, 8, 9, 10, 11, 12]
bi = [6, 7, 8, 9]
left = subset_rows([6*W[i] for i in mi] + [W[i]+W[i-3] for i in bi])
lk = keys(left, p)
order = np.argsort(lk)
sk = lk[order]
groups = defaultdict(list)
matches = 0
powers = 3**np.arange(13, dtype=np.int64)
for start in range(0, 3**13, 8192):
    ids = np.arange(start, min(start+8192, 3**13), dtype=np.int64)
    v = (ids[:, None] // powers) % 3
    rk = keys(v @ (4*W), p)
    ll, rr = np.searchsorted(sk, rk, "left"), np.searchsorted(sk, rk, "right")
    for j in np.flatnonzero(ll < rr):
        one = sum(1 << i for i in range(13) if v[j, i] == 1)
        two = sum(1 << i for i in range(13) if v[j, i] == 2)
        for group in order[ll[j]:rr[j]]:
            matches += 1
            lifts = groups[int(group)]
            s = one
            while True:
                lifts.append((two | s, two | (one ^ s)))
                if not s:
                    break
                s = (s-1) & one
print("2053: left masks, ternary words, matching (b,m,v), distinct (b,m), ordered lifts:",
      len(left), 3**13, matches, len(groups), sum(map(len, groups.values())), flush=True)

P = 4099
V = columns(23)
def col(k):
    j, i = divmod(k, P)
    return (1, -2, 1)[j]*V[i]

# At 4099 there are 36 new bits, split into two reflected 18-bit lists.
A = list(range(8198, 8209)) + list(range(4099, 4106))
B = [n-k for k in A]
ar = subset_rows([col(k) for k in A])
br = subset_rows([col(k) for k in B])
assert np.array_equal(br, -ar[:, ::-1])
ak = keys(ar, P)
ao = np.argsort(ak)
ak = ak[ao]

arm1 = list(range(p, p+13))
arm3 = list(range(3*p, 3*p+13))
tested = set(arm1 + arm3) | {j*P+i for j in range(3) for i in range(27)}
weight = {k: (-1)**k * comb(n, k) for k in tested}
def subset_weights(pos):
    a = [0]
    for k in pos:
        a += [x+weight[k] for x in a]
    return a
u1, u3 = subset_weights(arm1), subset_weights(arm3)

extensions = Counter()
joined = 0
moment_counts = [0]*4
certificates = []
for group, lifts in groups.items():
    mb, bb = group & 1023, group >> 10
    low = pick(bi, bb)
    fixed = low + [8209+i for i in low] + [2*p+i for i in pick(mi, mb)]
    fv = sum((col(k) for k in fixed), np.zeros(4, dtype=np.int64))
    target = keys(-br-fv, P)
    ll, rr = np.searchsorted(ak, target, "left"), np.searchsorted(ak, target, "right")
    count = int((rr-ll).sum())
    extensions[count] += 1
    joined += count*len(lifts)
    if not count:
        continue
    arm_by_m0 = defaultdict(list)
    for x, y in lifts:
        arm_by_m0[u1[x]+u3[y]].append((x, y))
    for j in np.flatnonzero(ll < rr):
        right = fixed + pick(B, int(j))
        for i in ao[ll[j]:rr[j]]:
            local = right + pick(A, int(i))
            need = -sum(weight[k] for k in local)
            for x, y in arm_by_m0.get(need, ()):
                support = sorted(local + pick(arm1, x) + pick(arm3, y))
                if not support:
                    continue
                moments = tuple(sum(weight[k]*k**d for k in support) for d in range(4))
                assert moments[0] == 0
                for d in range(4):
                    if moments[d] != 0:
                        break
                    moment_counts[d] += 1
                else:
                    certificates.append((support, moments))

print("4099: histogram {number of 36-bit extensions: number of (b,m) groups}:",
      dict(sorted(extensions.items())))
print("Joined ordered assignments on tested weights:", joined,
      "tested weights:", len(tested), "untested:", n+1-len(tested))
print("Nonempty zero-extensions with successive exact moment zeros:", moment_counts)
print("Exact counterexample count:", len(certificates), "first:", certificates[:1])

# A complete modular witness with ones ON a tested strip, not just at an untouched weight.
S = arm1
def integer_row(t):
    return sum((-1)**(N-k+t)*comb(N, k-t) for k in S)
rows = [integer_row(t) for t in range(4)]
assert (8191, 0) in groups[0]  # all thirteen ones in arm1, none in arm3
m0 = sum(weight[k] for k in S)
assert m0 == -comb(8223, 2065)-comb(8223, 2052) < 0
print("Support [2053,2065]: four row residues at each prime:",
      {p0: [r % p0 for r in rows] for p0 in (8209, 2053, 4099)})
print("Its exact M0 = -C(8223,2065)-C(8223,2052), hence deficit 0.")
```
