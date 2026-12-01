```python
from collections import defaultdict, Counter
from functools import cache
from math import comb
import sympy as sp

PARTS = {
    1: ((1,),),
    2: ((1, 2), (3,)),
    3: ((1, 2, 4), (3, 4), (5, 2), (1, 6), (7,)),
}
FAMILIES = ((4, 0), (3, 1), (2, 2))

def edge(i, j):
    i, j = sorted((i, j))
    return 1 << (j * (j - 1) // 2 + i)

@cache
def layout(h, P):
    block = [next(j for j, C in enumerate(P) if C & (1 << i)) for i in range(h)]
    project = tuple(sum(1 << j for j, C in enumerate(P) if N & C)
                    for N in range(1 << h))
    image = []
    for E in range(1 << comb(h, 2)):
        adj = [0] * h
        Q = 0
        for i in range(h):
            for j in range(i):
                if E & edge(i, j):
                    adj[i] |= 1 << j
                    adj[j] |= 1 << i
                    if block[i] != block[j]:
                        Q |= edge(block[i], block[j])
        for C in P:
            reach = C & -C
            while True:
                more = reach
                for i in range(h):
                    if reach & (1 << i):
                        more |= adj[i] & C
                if more == reach:
                    break
                reach = more
            if reach != C:
                Q = -1
                break
        image.append(Q)
    return project, tuple(image)

@cache
def allocations(h, P, N, n):
    # A vertex assigned to C can be contracted onto one fixed hub of N & C.
    # Its resulting star records both internal connectivity and crossing edges.
    stars = []
    for C in P:
        I = N & C
        if I:
            pivot = (I & -I).bit_length() - 1
            stars.append(sum(edge(i, pivot) for i in range(h)
                             if i != pivot and N & (1 << i)))
    dist = {0: 1}
    out = []
    for j in range(n + 1):
        out.append((n - j, tuple((A, comb(n, j) * w) for A, w in dist.items())))
        if j != n:
            nxt = defaultdict(int)
            for A, w in dist.items():
                for S in stars:
                    nxt[A | S] += w
            dist = nxt
    return tuple(out)

@cache
def profiles(h, P, counts):
    project, _ = layout(h, P)
    dist = {((0,) * ((1 << len(P)) - 1), 0): 1}
    for n, N in sorted((n, i) for i, n in enumerate(counts, 1) if n):
        j = project[N] - 1
        opts = allocations(h, P, N, n)
        nxt = defaultdict(int)
        for (c, A), w in dist.items():
            for left, masks in opts:
                q = c[:j] + (c[j] + left,) + c[j+1:]
                for S, v in masks:
                    nxt[q, A | S] += w * v
        dist = nxt
    return tuple((len(P) - 1 + sum(c), c, A, w) for (c, A), w in dist.items())

# Exact Kronecker evaluation. At these ranks there are <128 edges and
# at most 128^30 maximal chains. Theorem 4.9 bounds H*(1) by 2^29 times
# the number of maximal chains, so no coefficient carries in base 2^256.
BITS = 256
B = 1 << BITS

@cache
def H(h, E, counts):
    r = h - 1 + sum(counts)
    if r == 0:
        return 1
    levels = [0] * (r + 1)
    atoms = tops = 0
    for P in PARTS[h]:
        _, image = layout(h, P)
        for rq, c, A, w in profiles(h, P, counts):
            k = r - rq
            if k == 0:
                continue
            Q = image[E | A]
            if Q < 0:
                continue
            levels[k] += w * H(len(P), Q, c)
            if k == 1:
                atoms += w
            if k == r:
                tops += w
    assert atoms == E.bit_count() + sum(N.bit_count() * n
                                         for N, n in enumerate(counts, 1))
    assert tops == 1
    num = (-B)**r * (B - 1)
    for k, v in enumerate(levels[1:], 1):
        term = (v << (BITS * (k + 1))) - v
        num += term if k % 2 else -term
    value, rem = divmod(num, B - 1)
    assert rem == 0 and 0 < value < 1 << (BITS * r)
    return value

def coefficients(value, r):
    return [(value >> (BITS * i)) & (B - 1) for i in range(r)]

def gamma(hs):
    d = len(hs) - 1
    residual = list(hs)
    g = []
    for j in range(d // 2 + 1):
        v = residual[j]
        g.append(v)
        for i in range(d - 2*j + 1):
            residual[i+j] -= v * comb(d - 2*j, i)
    assert not any(residual)
    return g

def variations(signs):
    signs = [v for v in signs if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_counts(p):
    seq = [p, p.diff()]
    while seq[-1].degree() > 0:
        b = seq[-1]
        rem = -seq[-2].prem(b if b.LC() > 0 else -b)
        assert not rem.is_zero  # p is square-free
        seq.append(rem.primitive()[1])
    sgn = lambda a: int(sp.sign(a))
    plus = [sgn(f.LC()) for f in seq]
    minus = [s * (-1)**int(f.degree()) for s, f in zip(plus, seq)]
    zero = [sgn(f.TC()) for f in seq]
    return tuple(map(variations, (minus, zero, plus)))

t = sp.Symbol("t")
polys = {}
fail = []
root_totals = Counter()
for a, b in FAMILIES:
    stats = []
    for m in range(3, 25):
        r = m + 6
        counts = (0, 0, a, 0, 0, b, m)
        hs = coefficients(H(3, 0, counts), r)
        assert hs == hs[::-1]
        assert hs[0] == 1 - (2**a + 16 + 2**b) * 2**m + 32 * 3**m
        gs = gamma(hs)
        assert min(gs) > 0
        p = sp.Poly.from_list(gs[::-1], gens=t, domain=sp.ZZ)
        polys[a, b, m] = p
        factors = p.sqf_list()[1]
        cert = [(int(f.degree()), e, sturm_counts(f)) for f, e in factors]
        neg = sum(e * (v[0] - v[1]) for _, e, v in cert)
        pos = sum(e * (v[1] - v[2]) for _, e, v in cert)
        nonreal = int(p.degree()) - neg - pos
        simple = all(e == 1 for _, e, _ in cert)
        stats.append((m, int(p.degree()), neg, simple))
        root_totals.update(negative_gamma=neg, positive_gamma=pos, nonreal_gamma=nonreal)
        if neg != p.degree():
            fail.append((a, b, m))
            print("CANDIDATE", (a, b, m), "H ascending", hs,
                  "gamma ascending", gs, "factor Sturm variations (-inf,0,+inf)", cert,
                  flush=True)
        if m == 3:
            print("m=3", (a, b), "gamma", gs, "Sturm", cert, flush=True)
        if m == 24:
            print("m=24", (a, b), "g0, g_top", gs[0], gs[-1], "Sturm", cert, flush=True)
    print("family", (a, b), "(m,degree,negative,squarefree)", stats, flush=True)

print("totals", dict(root_totals), "failures", fail, flush=True)
if not fail:
    for a, b in FAMILIES:
        by_result = defaultdict(list)
        witness = {}
        for m in range(3, 23):
            p, q = polys[a, b, m], polys[a, b, m+2]
            assert q.degree() == p.degree() + 1
            common = p.gcd(q).degree()
            intervals = sp.polys.polytools.intervals([p.as_expr(), q.as_expr()], strict=True)
            rp, rq = [], []
            for j, ((lo, hi), mult) in enumerate(intervals):
                rp.extend([j] * mult.get(0, 0))
                rq.extend([j] * mult.get(1, 0))
            assert len(rp) == p.degree() and len(rq) == q.degree()
            assert common == sum(min(mult.get(0, 0), mult.get(1, 0)) for _, mult in intervals)
            strict = all(rq[i] < j < rq[i+1] for i, j in enumerate(rp))
            weak = all(rq[i] <= j <= rq[i+1] for i, j in enumerate(rp))
            kind = "strict" if strict else "weak only" if weak else "fails"
            by_result[kind].append(m)
            if not strict and kind not in witness:
                witness[kind] = (m, common, intervals)
        print("interlacing", (a, b), "by starting m", dict(by_result),
              "first non-strict witnesses", witness, flush=True)
```
