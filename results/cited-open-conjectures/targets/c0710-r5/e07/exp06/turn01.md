```python
from math import gcd, isqrt, prod
from collections import defaultdict, Counter
import numpy as np

L, H = 2048, 65536
primes = (3, 5, 7, 11, 13, 17)
P = prod(primes)
step = 8 * P
S = (0, 5, 14, 16, 17, 18, 24, 27, 28, 35, 43, 47, 50)
print("S residue counts:", [(p, len({k % p for k in S})) for p in primes])
benchmark = [k for k in range(57) if isqrt(1 + 24*k)**2 == 1 + 24*k]
print("benchmark:", len(benchmark), benchmark, flush=True)

# These masks reject individual nonsquares, never entire slopes on account of S.
K = np.arange(-54, 74, dtype=np.int64)
tables = []
for p in (19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89):
    x = np.arange(p, dtype=np.int64)
    u, v = x[:, None], x[None, :]
    b = ((2*v*v - u*u) % p)**2 % p
    q = 4*u*v*(v-u)*(u-2*v) % p
    qr = np.zeros(p, dtype=bool)
    qr[x*x % p] = True
    ok = qr[(b[..., None] + q[..., None]*K) % p]
    ok[..., (K > 56) | ((0 <= K) & (K <= 2))] = False
    tab = np.packbits(ok, axis=-1, bitorder="little").view("<u8").reshape(p*p, 2)
    tables.append((p, tab))

def normalized(u, v):
    n = 4*u*v*(v-u)*(u-2*v)
    d = (2*v*v-u*u)**2
    g = gcd(n, d)
    assert g == (4 if u % 2 == 0 else 1)
    q, B = n//g, d//g
    assert q and q % step == 0 and gcd(q, B) == 1
    assert all(isqrt(B+k*q)**2 == B+k*q for k in (0, 1, 2))
    return q, B

groups = defaultdict(list)
for v in range(1, H+1):
    groups[P//gcd(v, P)].append(v)

params = slopes = multiplicity_sum = 0
best_hist, window_hist, param_window_hist = Counter(), Counter(), Counter()
examples = {}

for M, vs in groups.items():
    # For p not dividing v, u/v must be 0, 1 or 2 mod p.
    # For p dividing v the factor v suffices; gcd(u,v)=1 is checked below.
    residues = np.array([0], dtype=np.int64)
    m = 1
    for p in primes:
        if M % p == 0:
            residues = (residues[:, None] + m*np.arange(p)).ravel()
            residues = residues[residues % p <= 2]
            m *= p
    assert m == M
    lifts = M*np.arange(1 + 2*H//M, dtype=np.int64)
    batch = max(1, 140000//(len(residues)*len(lifts)))
    for j in range(0, len(vs), batch):
        V = np.array(vs[j:j+batch], dtype=np.int64)[:, None, None]
        U = (V*residues[None, :, None] + H) % M - H + lifts
        take = (U <= H) & (np.maximum(np.abs(U), V) > L)
        u, v = U[take], np.broadcast_to(V, U.shape)[take]
        take = (np.gcd(u, v) == 1) & (u != 0) & (u != v) & (u != 2*v)
        u, v = u[take], v[take]
        params += len(u)

        # The four sign choices for the middle and last seed roots give
        # exactly t, (t-2)/(t-1), 2(t-1)/(t-2), 2/t for a signed slope.
        # Test once, weighting by the number of these parameters in the annulus.
        c = np.where(u % 2 == 0, 2, 1)
        keep = np.ones(len(u), dtype=bool)
        ways = np.ones(len(u), dtype=np.uint8)
        for n, d in ((u-2*v, u-v), (2*(u-v)//c, (u-2*v)//c), (2*v//c, u//c)):
            n, d = np.where(d < 0, -n, n), np.abs(d)
            height = np.maximum(np.abs(n), d)
            inside = (L < height) & (height <= H)
            ways += inside
            keep &= ~(inside & ((d < v) | ((d == v) & (n < u))))
        u, v, c, ways = u[keep], v[keep], c[keep], ways[keep]
        if not len(u):
            continue
        assert np.all(((((4//(c*c))*u*v % step)*(v-u) % step)*(u-2*v)) % step == 0)
        nw = int(ways.sum())
        slopes += len(u)
        multiplicity_sum += nw
        best_hist[3] += len(u)
        window_hist[3] += 55*len(u)
        param_window_hist[3] += 55*nw

        lo = np.full(len(u), 2**64-1, dtype=np.uint64)
        hi = lo.copy()
        for p, tab in tables:
            ix = (u % p)*p + v % p
            lo &= tab[ix, 0]
            hi &= tab[ix, 1]
        possible = lo | hi
        if 3 not in examples and np.any(possible == 0):
            i = int(np.flatnonzero(possible == 0)[0])
            x, y = int(u[i]), int(v[i])
            q, B = normalized(x, y)
            examples[3] = (abs(q), B, x, y, q, -54)
        for i in np.flatnonzero(possible):
            x, y = int(u[i]), int(v[i])
            q, B = normalized(x, y)
            bits = int(lo[i]) | (int(hi[i]) << 64)
            extra = []
            while bits:
                bit = bits & -bits
                k = bit.bit_length()-1-54
                z = B+k*q
                if z >= 0 and isqrt(z)**2 == z:
                    extra.append(k)
                bits -= bit
            if not extra:
                continue
            counts = [3 + sum(s <= k <= s+56 for k in extra) for s in range(-54, 1)]
            top = max(counts)
            best_hist[3] -= 1
            best_hist[top] += 1
            w = int(ways[i])
            for h, freq in Counter(counts).items():
                if h != 3:
                    window_hist[3] -= freq
                    window_hist[h] += freq
                    param_window_hist[3] -= freq*w
                    param_window_hist[h] += freq*w
            ex = (abs(q), B, x, y, q, counts.index(top)-54)
            if top not in examples or ex < examples[top]:
                examples[top] = ex

assert multiplicity_sum == params
assert sum(best_hist.values()) == slopes
assert sum(window_hist.values()) == 55*slopes
assert sum(param_window_hist.values()) == 55*params
print("parameter pairs:", params, "distinct signed reduced slopes:", slopes)
print("maximum hits -> distinct slopes:", sorted(best_hist.items()))
print("hits -> windows (distinct slopes):", sorted(window_hist.items()))
print("hits -> windows (all parameter pairs):", sorted(param_window_hist.items()))
for h, (_, B, u, v, q, s) in sorted(examples.items()):
    a = B+s*q
    hits = [(k, isqrt(a+k*q)) for k in range(57)
            if a+k*q >= 0 and isqrt(a+k*q)**2 == a+k*q]
    assert len(hits) == h and normalized(u, v) == (q, B)
    print(f"max={h} u={u} v={v} q={q} B={B} s={s} a={a} (index,root)={hits}")
```
