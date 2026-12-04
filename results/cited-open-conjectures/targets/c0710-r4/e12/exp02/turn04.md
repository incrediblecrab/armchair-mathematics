```python
from collections import Counter, defaultdict
from math import gcd, isqrt
import numpy as np

# Extend only the separated-pair branch to 1000 < u <= 10000.
# For each projective u:v mod p, pack all surviving k/d ratios into bits.
lo_u, hi_u = 1001, 10000
Ns = (70, 77)
placements = defaultdict(list)
for d in range(1, 7):
    for k in range(d+1, 77-d):
        g = gcd(k, d)
        placements[d//g, k//g].append((d, k))
ratios = sorted(placements)
R = len(ratios)
words = (R+63)//64
ds, ks = np.array(ratios, dtype=np.int64).T
primes = (131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
          181, 191, 193, 197, 199, 211, 223, 227, 229, 233)
tables = []
for p in primes:
    t = np.arange(p, dtype=np.int64)[:, None]
    qr = np.zeros(p, dtype=bool)
    qr[np.arange(p)**2 % p] = True
    good = np.zeros((p, 64*words), dtype=bool)
    good[:, :R] = qr[((2*t*ks)**2 + ((t*t-1)*ds)**2) % p]
    assert good[0, :R].all()  # infinity also passes every ratio
    table = np.packbits(good, axis=1, bitorder="little").view("<u8")
    residues = np.arange(hi_u+1, dtype=np.int32) % p
    inv = np.array([0]+[pow(i, -1, p) for i in range(1, p)], dtype=np.int32)
    tables.append((p, residues, inv[residues], table))

def hits(N, a, q):
    return [(i, isqrt(n)) for i in range(N)
            if (n := a+i*q) >= 0 and isqrt(n)**2 == n]

bench = {N: len(hits(N, 1, 24)) for N in Ns}
configs = Counter()
hist = {N: Counter() for N in Ns}
best = {N: (-1, None) for N in Ns}
ties = {N: set() for N in Ns}
tested = solutions = coprime = 0

def score(u, v, d0, k0, w):
    t, s = 2*k0*u*v+w, d0*(u*u-v*v)
    if t*v < s*u:
        return False
    roots = (t*v-s*u, t*v+s*u, t*u-s*v, t*u+s*v)
    g = gcd(*roots)
    x, y, X, Y = (r//g for r in roots)
    D = y*y-x*x
    for d, k in placements[d0, k0]:
        h = d//gcd(d, D)
        m = next(j for j in range(1, h+1) if j*j % h == 0)
        a, q = (m*x)**2, m*m*D//d
        assert all(a+i*q == (m*r)**2 for i, r in ((0,x),(d,y),(k,X),(k+d,Y)))
        for N in Ns:
            slack = N-1-k-d
            if slack < 0:
                continue
            configs[N] += 1
            base = a-slack*q
            bits = [n >= 0 and isqrt(n)**2 == n
                    for n in range(base, base+(N+slack)*q, q)]
            count = sum(bits[:N])
            for i in range(slack+1):
                if i:
                    count += bits[N+i-1]-bits[i-1]
                hist[N][count] += 1
                A = base+i*q
                if count == bench[N]:
                    ties[N].add((A,q))
                if count > best[N][0]:
                    cert = hits(N,A,q)
                    assert len(cert) == count
                    best[N] = count, (N,A,q,cert,(u,v,d,k))
                    if count > bench[N]:
                        print("COUNTEREXAMPLE", best[N], flush=True)
    return True

for lo in range(lo_u, hi_u+1, 32):
    hi = min(lo+31, hi_u)
    uu = np.arange(lo, hi+1, dtype=np.int32)[:, None]
    vv = np.arange(1, hi, dtype=np.int32)
    ii, jj = np.nonzero((vv < uu) & (np.gcd(uu, vv) == 1))
    U, V = ii+lo, jj+1
    coprime += len(U)
    masks = None
    for h, (p, rem, inv, table) in enumerate(tables, 1):
        block = table[(rem[U]*inv[V]) % p]
        if masks is None:
            masks = block
        else:
            masks &= block
        if h in (9, 12, 16, 20):
            ok = np.any(masks, axis=1)
            U, V, masks = U[ok], V[ok], masks[ok]
    for i, j in zip(*np.nonzero(masks)):
        u, v = int(U[i]), int(V[i])
        uv, delta = u*v, u*u-v*v
        bits = int(masks[i,j])
        while bits:
            bit = bits & -bits
            bits -= bit
            d0, k0 = ratios[64*int(j) + bit.bit_length()-1]
            tested += 1
            n = (2*k0*uv)**2 + (d0*delta)**2
            w = isqrt(n)
            if w*w == n and score(u,v,d0,k0,w):
                solutions += 1
    if (lo-lo_u)//32 % 64 == 63:
        print("through u", hi, "new admissible solutions", solutions, flush=True)

print("range", (lo_u,hi_u), "coprime pairs", coprime, "ratios", R,
      "exact square tests after modular sieve", tested,
      "admissible (u,v,ratio) solutions", solutions)
for N in Ns:
    print("N", N, "separated configurations", configs[N], "window incidences by hits",
          sorted(hist[N].items()), "ties", sorted(ties[N]), "best", best[N])
```
