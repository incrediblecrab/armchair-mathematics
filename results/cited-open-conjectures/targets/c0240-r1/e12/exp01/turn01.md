```python
from itertools import product
from math import gcd
from random import Random

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rotate(h, t, n):
    return ((h << t) | (h >> (n - t))) & ((1 << n) - 1)

def rank(cols, h):
    piv = {}
    for i in bits(h):
        x = cols[i]
        while x:
            j = x.bit_length() - 1
            if j not in piv:
                piv[j] = x
                break
            x ^= piv[j]
    return len(piv)

# For fixed off-coordinate traces, down-compression replaces each bit slice
# by an initial segment. Every new difference is contained in an old one.
slices = [(), (0,), (1,), (0, 1)]
for A, B in product(slices, repeat=2):
    old = [a ^ b for a in A for b in B]
    new = [a ^ b for a in range(len(A)) for b in range(len(B))]
    assert all(any(e <= f for f in old) for e in new)

# Exhaust all two-bit host and word patterns, including empty/full fibers.
local = 0
for h, x, y in product(range(4), repeat=3):
    delta = x ^ y
    if delta & ~h:
        continue
    local += 1
    parity_changed = delta.bit_count() % 2
    assert not parity_changed or h != 0
    assert parity_changed or not (delta & 1) or h == 3
print("compression slice pairs:", 16, "admissible local fiber triples:", local)

def find_labels(n, h):
    base = list(bits(h))
    k = len(base)
    if not k:
        return (0,) * n, 0
    hosts = sorted({rotate(h, t, n) for t in range(n)})
    through = [[j for j, H in enumerate(hosts) if H >> i & 1] for i in range(n)]
    rest = [i for i in range(n) if not (h >> i & 1)]
    rng = Random(n * (1 << n) + h)
    for trial in range(1, 2001):
        col = [0] * n
        spans = [{0} for _ in hosts]
        def put(i, v):
            col[i] = v
            for j in through[i]:
                s = spans[j]
                s.update([x ^ v for x in s])
        for j, i in enumerate(base):
            put(i, 1 << j)
        rng.shuffle(rest)
        for i in rest:
            forbidden = set().union(*(spans[j] for j in through[i]))
            avail = [v for v in range(1, 1 << k) if v not in forbidden]
            if not avail:
                break
            put(i, rng.choice(avail))
        else:
            assert all(rank(col, H) == k for H in hosts)
            return tuple(col), trial
    return None, 2000

def dual(n, h, col):
    # The primal columns on h are the standard basis; use a kernel basis.
    out = [0] * n
    base = list(bits(h))
    for j, i in enumerate(bits(((1 << n) - 1) ^ h)):
        out[i] = 1 << j
        for a in bits(col[i]):
            out[base[a]] |= 1 << j
    return tuple(out)

def quotient_certificates(n):
    full = (1 << n) - 1
    perms = [tuple((a*i+b) % n for i in range(n))
             for a in range(1, n) if gcd(a, n) == 1 for b in range(n)]
    cert = {}
    seen = set()
    failed = []
    reps = peak = 0
    for h in range(1 << n):
        if h.bit_count() > n // 2 or h in seen:
            continue
        reps += 1
        idx = list(bits(h))
        orbit = {}
        for p in perms:
            image = sum(1 << p[i] for i in idx)
            orbit.setdefault(image, p)
        seen.update(orbit)
        col, trials = find_labels(n, h)
        peak = max(peak, trials)
        if col is None:
            failed.append(h)
            continue
        co = dual(n, h, col)
        for image, p in orbit.items():
            c, d = [0]*n, [0]*n
            for i, j in enumerate(p):
                c[j], d[j] = col[i], co[i]
            cert[image], cert[full ^ image] = tuple(c), tuple(d)
    checked = 0
    for h, col in cert.items():
        k = h.bit_count()
        assert all(0 <= v < (1 << k) for v in col)
        for t in range(n):
            assert rank(col, rotate(h, t, n)) == k, (n, h, t)
            checked += 1
    print("quotient", n, "affine/complement reps:", reps, "certified masks:", len(cert),
          "translate rank checks:", checked, "max trials:", peak, "failed reps:", failed,
          flush=True)
    return cert

examples = {
    13: [0, 1, 3, 4, 7, 10, 13, 16, 19, 25],
    15: [0, 2, 5, 7, 9, 13, 15, 17, 24, 28],
}
for m, D in examples.items():
    cert = quotient_certificates(m)
    h = sum(1 << i for i in D)
    bottom = h & ((1 << m) - 1)
    top = h >> m
    P, C = bottom | top, bottom & top
    if P not in cert or C not in cert:
        print("example missing quotient certificate", m)
        continue
    u, v = cert[P], cert[C]
    cols = list(u) + [u[i] ^ (v[i] << P.bit_count()) for i in range(m)]
    sizes = []
    for t in range(2*m):
        H = rotate(h, t, 2*m)
        signatures = {0}
        for i in bits(H):
            signatures |= {s ^ cols[i] for s in signatures}
        sizes.append(len(signatures))
    assert min(sizes) == max(sizes) == 1 << len(D)
    print("lift n =", 2*m, "D =", D, "P =", list(bits(P)), "C =", list(bits(C)),
          "columns =", cols, "distinct subset signatures per translate =", sizes,
          flush=True)
```
