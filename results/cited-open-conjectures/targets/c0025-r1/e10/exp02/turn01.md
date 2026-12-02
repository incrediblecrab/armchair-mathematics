```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement
from math import lcm, prod

N = 10
EMPTY, HIT = (1, 1), (0, 0)

def span(basis):
    out = [0]
    for b in basis:
        out += [x ^ b for x in out]
    return out

def echelon(rows):
    piv = {}
    for x in rows:
        while x and x.bit_length() - 1 in piv:
            x ^= piv[x.bit_length() - 1]
        if x:
            piv[x.bit_length() - 1] = x
    return piv

def nullspace(rows, n):
    piv = echelon(rows)
    for i in range(n):
        if i not in piv:
            x = 1 << i
            for j in sorted(piv):
                if (piv[j] & x).bit_count() & 1:
                    x |= 1 << j
            yield x

def mask(values):
    out = 0
    for v in values:
        out |= 1 << v
    return out

@cache
def xor_sum(a, b):
    return mask(i ^ j for i in range(a.bit_length()) if a >> i & 1
                      for j in range(b.bit_length()) if b >> j & 1)

@cache
def join(a, b):
    if HIT in (a, b):
        return HIT
    f, t = xor_sum(a[0], b[0]), xor_sum(a[1], b[1])
    return HIT if f & 128 or t & 8 else (f, t)

def polymul(a, b):
    x = 0
    while b:
        if b & 1:
            x ^= a
        a, b = a << 1, b >> 1
    return x

def rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

def root_order(p):
    x, j = rem(2, p), 1
    while x != 1:
        x, j = rem(x << 1, p), j + 1
    return j

@cache
def monomials(n):
    pairs = list(combinations_with_replacement(range(n), 2))
    terms = [(1 << i) | (1 << j) for i, j in pairs]
    return [sum(1 << k for k, t in enumerate(terms) if x & t == t)
            for x in range(1 << n)]

def gl(m, q):
    return prod(q**m - q**i for i in range(m))

@cache
def layer(ps, r, m):
    # Homogeneous elementary divisors p^r, each of multiplicity m.
    d = ps[0].bit_length() - 1
    n = len(ps) * d * r * m
    if n & 1:
        return {}
    cgl = (2**(d * (r-1) * m*m) * gl(m, 2**d))**len(ps)

    if ps == (3,) and r == 1 and m >= 4:
        # Identity: every nonsingular form in dimension >=4 has a minus plane.
        s = m // 2
        k = 2**(1 + s*(s-1)) * prod(4**i - 1 for i in range(1, s))
        return {(e, HIT): F(1, k * (2**s - (-1)**e)) for e in (0, 1)}

    if ps == (7,) and r == 1:
        # A nondegenerate Hermitian space over F4 has a nonsingular line.
        u = 2**(m*(m-1)//2) * prod(2**i - (-1)**i for i in range(1, m+1))
        return {(m % 2, HIT): F(1, u)}

    if ps == (3,) and r == 2 and m >= 2:
        # g(a,b)=(a+b,b). Q=diag(S).a + a^T S b + R(b), S symmetric.
        # Nonalternating invertible S always gives a stabilized minus plane:
        # choose diag(S).b=1 with S*b != diag(S), then choose a with Q=1.
        pairs = list(combinations_with_replacement(range(m), 2))
        alt = nonalt = 0
        for z in range(1 << len(pairs)):
            rows = [0]*m
            for k, (i, j) in enumerate(pairs):
                if z >> k & 1:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            if len(echelon(rows)) == m:
                if any(v >> i & 1 for i, v in enumerate(rows)):
                    nonalt += 1
                else:
                    alt += 1
        R = 1 << len(pairs)
        # Gauss sign is (-1)^R(b0), b0=S^{-1}diag(S).
        return {(0, (1, 3)): F(alt*R, cgl),
                (0, HIT): F(nonalt*R, 2*cgl), (1, HIT): F(nonalt*R, 2*cgl)}

    cols = []
    for p in ps:
        h = 1
        for _ in range(r):
            h = polymul(h, p)
        k = h.bit_length() - 1
        block = [1 << i for i in range(1, k)] + [h ^ (1 << k)]
        for _ in range(m):
            offset = len(cols)
            cols.extend(b << offset for b in block)
    g = span(cols)
    mon = monomials(n)
    rows = (mon[v] ^ mon[g[v]] for v in range(1 << n) if v.bit_count() <= 2)
    kernels = nullspace(rows, n*(n+1)//2)
    tables = [sum(((c & a).bit_count() % 2) << v for v, a in enumerate(mon))
              for c in kernels]
    fixed = [v for v, w in enumerate(g) if w == v]
    two = [v for v, w in enumerate(g) if g[w] == v]
    three = [v for v, w in enumerate(g) if g[w] == v ^ w]
    hist = Counter()
    for table in span(tables):
        gauss = (1 << n) - 2*table.bit_count()
        if abs(gauss) != 1 << (n//2):
            continue
        def Q(v):
            return table >> v & 1
        if any(Q(v) for v in three):
            sig = HIT
        else:
            f = mask(Q(u) | Q(v) << 1 | Q(u ^ v) << 2 for u in fixed for v in fixed)
            t = mask(Q(v) | Q(v ^ g[v]) << 1 for v in two)
            sig = HIT if f & 128 or t & 8 else (f, t)
        hist[gauss < 0, sig] += 1
    return {k: F(v, cgl) for k, v in hist.items()}

def partitions(n, top):
    if n == 0:
        yield ()
    for i in range(1, min(n, top)+1):
        for tail in partitions(n-i, i):
            yield (i,) + tail

def options(ps):
    d = (ps[0].bit_length()-1)*len(ps)
    odd = root_order(ps[0])
    yield 0, 0, 0, 1, EMPTY, F(1)
    for k in range(1, N//d+1):
        for part in partitions(k, k):
            layers = sorted(Counter(part).items())
            # Between unequal lengths there are 2^h choices of cross pairing,
            # versus a 2^(2h) factor in the GL centralizer. Orthogonalizing
            # against the longest layer leaves the shorter module unchanged.
            h = d*sum(r*m*b for i, (r, m) in enumerate(layers)
                             for s, b in layers[i+1:])
            hist = {(0, EMPTY): F(1, 2**h)}
            for r, m in layers:
                nxt = defaultdict(F)
                for (e, a), v in hist.items():
                    for (f, b), w in layer(ps, r, m).items():
                        if w:
                            nxt[e ^ f, join(a, b)] += v*w
                hist = nxt
            rank_parity = (k*d - (len(part) if ps == (3,) else 0)) % 2
            order = odd * (1 << (max(part)-1).bit_length())
            for (e, sig), w in hist.items():
                yield k*d, e, rank_parity, order, sig, w

irred = []
for p in range(3, 1 << (N+1), 2):
    if all(rem(p, h) for h in irred if 2*(h.bit_length()-1) <= p.bit_length()-1):
        irred.append(p)

dist = {(0, 0, 0, 1, EMPTY): F(1)}
for p in irred:
    reciprocal = int(bin(p)[2:][::-1], 2)
    if reciprocal < p:
        continue
    ps = tuple(sorted({p, reciprocal}))
    if len(ps)*(p.bit_length()-1) > N:
        continue
    nxt = defaultdict(F)
    for d, e, k, o, b, w in options(ps):
        for (n, f, j, s, a), v in dist.items():
            if n+d <= N:
                nxt[n+d, e ^ f, j ^ k, lcm(o, s), join(a, b)] += v*w
    dist = nxt

miss = defaultdict(F)
total = F(0)
for (n, minus, rank_parity, order, sig), w in dist.items():
    if (n, minus, rank_parity) == (10, 0, 0):
        total += 2*w
        if sig != HIT:
            miss[order] += 2*w
assert total == 1 and miss[31] == F(6, 31)
delta = sum(miss.values())
group_order = 2**20 * 31 * prod(4**i-1 for i in range(1, 5))
print("Omega order:", group_order, "total mass:", total)
print("Derangement mass by order:", {k: str(miss[k]) for k in sorted(miss)})
print("Derangements:", delta*group_order, "delta:", delta)
print("Beyond order 31:", delta-miss[31], "margin over 89/325:", delta-F(89,325))
```
