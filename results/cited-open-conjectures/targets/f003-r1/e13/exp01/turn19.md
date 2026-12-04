```python
from math import gcd
import numpy as np

# Couple the two 11-local computations for J4 at their common subgroup:
# L = PSU3(11):2, E = Syl_11(L), P = N_L(E), Y = N_J4(E).
# The 11-local model for Y is E : (5 x 2.S4). Compute full k_Y, fuse
# the previously tested L representatives in Y, and subtract overlaps
# before combining the two sets of certified ambient pairs.
p = 11
I = np.eye(2, dtype=np.int16)
sigma = np.diag([1, -1]).astype(np.int16) % p

def mm(a, b):
    return (a @ b) % p

def mp(a, k):
    r = I
    while k:
        if k & 1:
            r = mm(r, a)
        a = mm(a, a)
        k //= 2
    return r

def code(a):
    return np.sum(a.reshape(a.shape[:-2]+(4,)).astype(np.int64)
                  * np.array([1, 11, 121, 1331]), axis=-1)

# In the preceding unitary model the primitive field element is 15 = 4+i.
# Multiplication by (4+i)^21 is the action of the order-40 torus.
alpha = mp(np.array([[4, -1], [1, 4]], dtype=np.int16) % p, 21)
assert np.array_equal(mp(alpha, 40), I)
assert all(not np.array_equal(mp(alpha, 40//q), I) for q in (2, 5))
f = mp(alpha, 5)
i, j = mp(f, 2), mm(f, sigma)
assert np.array_equal(mm(i, i), -I % p) and np.array_equal(mm(j, j), -I % p)
assert np.array_equal(mm(j, i), -mm(i, j) % p)
quat = np.array([s*v % p for v in (I, i, j, mm(i, j)) for s in (1, -1)])
qc = np.sort(code(quat))
raw = np.arange(p**4, dtype=np.int32)
gl = ((raw[:, None] // np.array([1, 11, 121, 1331])) % p).astype(np.int16).reshape(-1, 2, 2)
def det(a):
    return (a[..., 0, 0]*a[..., 1, 1] - a[..., 0, 1]*a[..., 1, 0]) % p
gl = gl[det(gl) != 0]
def mi(a):
    di = np.array([0]+[pow(v, -1, p) for v in range(1, p)], dtype=np.int16)[det(a)]
    b = a[..., ::-1, ::-1].copy()
    b[..., 0, 1] = -a[..., 0, 1]
    b[..., 1, 0] = -a[..., 1, 0]
    return (di[..., None, None]*b) % p
gli = mi(gl)
ok = np.ones(len(gl), dtype=bool)
for v in (i, j):
    ok &= np.isin(code(mm(gl, mm(v, gli))), qc)
K = gl[ok]
K = np.concatenate((I[None], K[code(K) != code(I)]))
assert len(K) == 240
idx = np.full(p**4, -1, dtype=np.int32)
idx[code(K)] = np.arange(240)
kt = idx[code(mm(K[:, None], K[None, :]))]
ki = idx[code(mi(K))]
assert np.all(kt >= 0) and np.all(kt[np.arange(240), ki] == 0)
Pmat = np.array([mm(mp(alpha, k), sigma if e else I)
                 for e in range(2) for k in range(40)])
pk = idx[code(Pmat)]
assert np.all(pk >= 0) and len(set(pk)) == 80
assert len(set(map(int, det(K)))) == 10

# v=x+iy encodes a two-vector, t the Heisenberg center.
# The alternating term -det(v,w) agrees with the unitary model.
v = np.arange(121, dtype=np.int32)
xy = np.array([v % 11, v // 11], dtype=np.int32).T
ax = (K @ xy.T) % p
action = ax[:, 0, :] + p*ax[:, 1, :]
add = (xy[:, None, :] + xy[None, :, :]) % p
add = add[..., 0] + p*add[..., 1]
minus_wedge = (xy[:, 1, None]*xy[None, :, 0] - xy[:, 0, None]*xy[None, :, 1]) % p
neg = (-xy) % p
neg = neg[:, 0] + p*neg[:, 1]
dk = det(K).astype(np.int32)
def enc(x, t, g):
    return x + 121*(t + 11*g)
def dec(a):
    a = np.asarray(a)
    return a % 121, a//121 % 11, a//1331
def mul(a, b):
    x, t, g = dec(a)
    w, u, d = dec(b)
    y = action[g, w]
    return enc(add[x, y], (t + dk[g]*u + minus_wedge[x, y]) % 11, kt[g, d])
def inv(a):
    x, t, g = dec(a)
    k = ki[g]
    return enc(action[k, neg[x]], (-dk[k]*t) % 11, k)
def pw(a, n):
    z = 0
    while n:
        if n & 1:
            z = mul(z, a)
        n //= 2
        if n:
            a = mul(a, a)
    return z
def fromP(x, t, k, e):
    return int(enc(x, t, pk[k+40*e]))

Y = np.arange(1331*240, dtype=np.int32)
Yinv = inv(Y)
P = Y[np.isin(dec(Y)[2], pk)]
Pinv = inv(P)
assert len(Y) == 319440 and len(P) == 106480
assert np.all(mul(Y, Yinv) == 0) and np.all(mul(Yinv, Y) == 0)
cl = np.full(len(Y), -1, dtype=np.int32)
reps, orbits = [], []
for s in Y:
    if cl[s] >= 0:
        continue
    orbit = np.unique(mul(Yinv, mul(s, Y)))
    assert np.all(cl[orbit] == -1)
    cl[orbit] = len(reps)
    reps.append(int(s))
    orbits.append(orbit)
def powers(s):
    row = [0]
    z = s
    while z:
        row.append(int(cl[z]))
        z = mul(z, s)
        assert len(row) <= len(Y)
    return row
pm = [powers(s) for s in reps]
assert int(cl[0]) == 0 and sum(map(len, orbits)) == len(Y)
for row in pm:
    for a, d in enumerate(row):
        assert pm[d] == [row[a*b % len(row)] for b in range(len(row)//gcd(a, len(row)))]
print("Complete J4 11-normalizer census: |Y|, |P|, classes =",
      len(Y), len(P), len(pm), flush=True)

# The five earlier L counts, for their actual representatives and h=s^(|s|/11).
old = [((1, 0, 10, 0), 132616), ((0, 1, 20, 0), 33033),
       ((1, 0, 0, 1), 602096), ((1, 0, 5, 1), 968), ((11, 0, 5, 1), 968)]
oldP = []
for local, (tup, kL) in enumerate(old):
    s = fromP(*tup)
    c = int(cl[s])
    h = int(pw(s, len(pm[c])//11))
    po = np.unique(mul(Pinv, mul(s, P)))
    ho = np.unique(mul(Pinv, mul(h, P)))
    assert np.all(cl[po] == c)
    assert not any(np.intersect1d(po, item[3]).size for item in oldP)
    oldP.append((local, c, kL, po, ho))
print("L ids 0..4 -> Y ids:", [x[1] for x in oldP], flush=True)

tested = []
for c, row in enumerate(pm):
    n = len(row)
    if n % 22 or (n//11) & (n//11-1):
        continue
    s = reps[c]
    roots = [(d, pm[d].index(c)) for d in [c]+[d for d in range(len(pm)) if d != c]
             if c in pm[d]]
    targets = {}
    for d, a in roots:
        for b, h in enumerate(pm[d][1:], 1):
            targets.setdefault(h, (d, a, b))
    counts = {}
    for hc, (d, a, b) in targets.items():
        h = int(pw(reps[d], b))
        k = int(np.count_nonzero(cl[mul(orbits[c], h)] == c))
        dual = int(np.count_nonzero(cl[mul(s, orbits[hc])] == c))
        assert k*len(orbits[hc]) == dual*len(orbits[c])
        counts[hc] = k
    b = n//11
    h = int(pw(s, b))
    hc = int(cl[h])
    kY = counts[hc]
    assert kY > 0
    # Compare using a P representative of this Y-class to maximize the
    # availability of earlier L counts. Conjugating h in Y does not change kY.
    best = (kY, [], h)
    for oldid, c0, _, po0, _ in oldP:
        if c0 != c:
            continue
        z = int(pw(fromP(*old[oldid][0]), b))
        assert cl[z] == hc
        inc = []
        for lid, cc, kL, po, ho in oldP:
            if cc != c or not np.any(ho == z):
                continue
            overlap = int(np.count_nonzero(np.isin(mul(po, z), po)))
            assert overlap <= kL
            inc.append((lid, kL, overlap))
        bound = kY + sum(kL-overlap for _, kL, overlap in inc)
        if bound > best[0]:
            best = (bound, inc, z)
    print("LOCAL EXACT", ("Y", c, c, 1, b, hc, kY),
          "|s|", n, "representative (v,t,K-index)", tuple(map(int, dec(s))),
          "centralizer", len(Y)//len(orbits[c]),
          "roots (id,order,a)", [(d, len(pm[d]), a) for d, a in roots],
          "targets (id,order,kY)", [(h0, len(pm[h0]), k) for h0, k in counts.items()],
          "union J4 lower bound", best[0], "contributions (L-id,kL,overlap)", best[1],
          flush=True)
    tested.append(c)
print("All mixed {2,11} Y-classes tested", tested,
      "; Y fusion is certified, but no nonfusion or ambient J4 coefficient is inferred.")
```
