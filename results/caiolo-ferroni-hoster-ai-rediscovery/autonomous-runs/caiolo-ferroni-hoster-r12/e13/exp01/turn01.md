```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, prod
import sympy as sp
from sympy.polys.rings import ring

R, q = ring("q", sp.QQ)  # Every factor has n = dimension + q.
zero, one = R.zero, R.one
Q, X = q.as_expr(), sp.Symbol("x")

@cache
def choose(a, k):
    v = one
    for j in range(k):
        v = v * (q + a - j)
    return v.quo_ground(factorial(k))

def permutations_of_equal_sizes(D):
    return prod(factorial(v) for v in Counter(D).values())

@cache
def profiles(k, lo=1):
    if k == 0:
        return ((),)
    return tuple((d,) + tail for d in range(lo, k + 1)
                 for tail in profiles(k - d, d))

@cache
def venn(r, D):
    # Ordered slots. Once nonsingleton regions are filled, the singleton
    # regions are forced. Process supersets before subsets.
    m = len(D)
    masks = sorted((s for s in range(1, 1 << m) if s.bit_count() >= 2),
                   key=int.bit_count, reverse=True)
    members = [[i for i in range(m) if s >> i & 1] for s in masks]
    supers = [[j for j in range(h) if masks[j] & s == s]
              for h, s in enumerate(masks)]
    cap = [r - 1 - sum(D[i] for i in ids) for ids in members]
    left = [r - d for d in D]
    v = [0] * len(masks)
    by_union = Counter()

    def visit(h, used, denominator):
        if h == len(masks):
            u = used + sum(left)
            by_union[u] += factorial(u) // (
                denominator * prod(factorial(z) for z in left))
            return
        ids = members[h]
        hi = min(cap[h] - sum(v[j] for j in supers[h]),
                 min(left[i] for i in ids))
        for z in range(hi + 1):
            v[h] = z
            for i in ids:
                left[i] -= z
            visit(h + 1, used + z, denominator * factorial(z))
            for i in ids:
                left[i] += z

    visit(0, 0, 1)
    return sum((c * choose(r, u) for u, c in by_union.items()), zero)

@cache
def partitions_of_slots(D):
    # Set partitions of labelled positions, collected by group signature.
    if not D:
        return (((), 1),)
    out = Counter()
    d = D[-1]
    for P, w in partitions_of_slots(D[:-1]):
        out[tuple(sorted(P + ((d,),)))] += w
        for i, B in enumerate(P):
            out[tuple(sorted(P[:i] + P[i+1:] + (B + (d,),)))] += w
    return tuple(out.items())

def arbitrary(r, D):
    return prod((choose(r, r - d) for d in D), start=one)

def decorated(r, P, limit):
    total = zero
    for E in product(*(range(max(B), min(sum(B), limit) + 1) for B in P)):
        if sum(E) <= limit:
            term = ordered(r, tuple(sorted(E)))
            for e, B in zip(E, P):
                term = term * spanning(e, B)
            total = total + term
    return total

@cache
def spanning(r, D):
    # Ordered single blocks whose join is the entire rank-r factor.
    if sum(D) < r:
        return zero
    total = arbitrary(r, D)
    if max(D) == r:
        return total
    for P, w in partitions_of_slots(D):
        total = total - w * decorated(r, P, r - 1)
    return total

def compressed(r, D):
    # Sum large Venn tables by their join partition. Every input block
    # belongs to one component of its join. For q>0 its lines are
    # connected by rank-two pencils; for q=0 every proper flat is single.
    # The discrete partition is exactly the admissible ordered tuples.
    total = arbitrary(r, D)
    for P, w in partitions_of_slots(D):
        if len(P) < len(D):
            total = total - w * decorated(r, P, sum(D))
    return total

@cache
def ordered(r, D):
    assert D and sum(D) < r
    if len(D) <= 4:
        ans = venn(r, D)
        if len(D) >= 2:
            assert ans == compressed(r, D)
        return ans
    return compressed(r, D)

@cache
def factor_flats(r):
    a = [((), one), ((r,), one)]
    for k in range(1, r):
        for D in profiles(k):
            a.append((D, ordered(r, D).quo_ground(permutations_of_equal_sizes(D))))
    return tuple(a)

@cache
def subflats(D):
    counts = {(): one}
    for d in D:
        new = defaultdict(lambda: zero)
        for B, w in counts.items():
            for C, z in factor_flats(d):
                key = tuple(sorted(B + C))
                new[key] = new[key] + w*z
        counts = dict(new)
    return tuple(counts.items())

@cache
def b(D):
    if not D:
        return (one,)
    k = sum(D)
    out = [zero] * (k + 1)
    for B, w in subflats(D):
        j = k - sum(B)
        if j:
            w = (-1)**(j + 1) * w
            for i, value in enumerate(b(B)):
                t = w * value
                for h in range(i, i + j + 1):
                    out[h] = out[h] + t
    return tuple(out)

def chow(r):
    H = [zero] * (r + 1)
    for B, w in subflats((r,)):
        j = r - sum(B)
        for i, v in enumerate(b(B)):
            H[i+j] = H[i+j] + (-1)**j*w*v
    assert H.pop() == zero and H == H[::-1]
    residual = H.copy()
    G = []
    for i in range((r-1)//2 + 1):
        g = residual[i]
        G.append(g)
        for j in range(r-2*i):
            residual[i+j] = residual[i+j] - comb(r-1-2*i, j)*g
    assert not any(residual)
    return [sp.Poly(p.as_expr(), Q, domain=sp.QQ) for p in G]

def exact_int(v):
    assert sp.denom(v) == 1
    return int(v)

def differences(p, start):
    row = [exact_int(p.eval(start+i)) for i in range(p.degree()+1)]
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a, b in zip(row, row[1:])]
    return out

def integer_sign_certificate(p):
    # On the tail, use p(m+k) = sum_j delta^j p(m) binom(k,j).
    row = differences(p, 0)
    prefix = []
    for m in range(1001):
        if row[0] > 0 and min(row) >= 0:
            return m, min(row), prefix
        prefix.append(row[0])
        row = [a+b for a, b in zip(row, row[1:])] + row[-1:]
    raise ArithmeticError("No Newton tail found")

def specialized_sturm(r, n, G):
    g = [exact_int(p.eval(n-r)) for p in G]
    h = sp.Poly(sum(a*X**i*(1+X)**(r-1-2*i)
                    for i, a in enumerate(g)), X, domain=sp.ZZ)
    def variations(signs):
        v = [s for s in signs if s]
        return sum(a != b for a, b in zip(v, v[1:]))
    f = h.sqf_part()
    seq = f.sturm()
    V = (variations([sp.sign(v.LC())*(-1)**v.degree() for v in seq]),
         variations([sp.sign(v.eval(0)) for v in seq]),
         variations([sp.sign(v.LC()) for v in seq]))
    print("SPECIALIZATION", (r,n), "H ascending", h.all_coeffs()[::-1],
          "square-free degree", f.degree(), "Sturm (-inf,0,+inf)", V,
          "multiplicities", [(v.degree(), e) for v,e in h.sqf_list()[1]],
          flush=True)

for r in (5, 6, 7):
    G = chow(r)
    a, b1, c = G[:3]
    if len(G) == 3:
        disc = b1*b1 - 4*a*c
    else:
        d = G[3]
        disc = b1*b1*c*c - 4*a*c**3 - 4*b1**3*d - 27*a*a*d*d + 18*a*b1*c*d
    print("RANK", r, "gamma degrees", [p.degree() for p in G],
          "discriminant degree", disc.degree(), flush=True)
    for k in (0, 1, 2):
        print("n", r+k, "gamma", [exact_int(p.eval(k)) for p in G],
              "discriminant", exact_int(disc.eval(k)))
    if r in (5,6):
        assert [p.eval(0) for p in G] == {5:[1,22,16], 6:[1,52,136]}[r]
        assert [p.eval(1) for p in G] == {5:[120,960,360], 6:[720,11498,14424]}[r]

    # Reconstruct the union-size Venn counts for the largest profile.
    D = (1,) * (r-1)
    p = sp.Poly(ordered(r,D).as_expr(), Q, domain=sp.QQ)
    weights = differences(p, -r)
    divisor = permutations_of_equal_sizes(D)
    assert all(w >= 0 and w % divisor == 0 for w in weights)
    support = [(u, w//divisor) for u,w in enumerate(weights) if w]
    print("all-line coatom, (union size, unordered coefficient):",
          support if r <= 6 else (support[:2], support[-2:]), flush=True)

    bad = set()
    gamma_certs = []
    for p in G:
        m, low, prefix = integer_sign_certificate(p)
        gamma_certs.append((r+m, low, min(prefix) if prefix else None))
        bad.update(r+k for k,v in enumerate(prefix) if v <= 0)
    print("gamma Newton certificates (start n, min difference, prefix min)",
          gamma_certs, flush=True)

    if r in (5,6):
        delta_n = disc.shift(-r)
        boxes = delta_n.intervals(eps=sp.Rational(1,256))
        print("all real discriminant roots in n, with multiplicity", boxes, flush=True)
        probes = {r}
        for (lo,hi), mult in boxes:
            probes.update(range(max(r,int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
        signs = [(n,int(sp.sign(delta_n.eval(n)))) for n in sorted(probes)]
        print("integer cell probes (n,sign)", signs, flush=True)
        bad.update(n for n,sign in signs if sign <= 0)

    m, low, prefix = integer_sign_certificate(disc)
    print("discriminant Newton certificate (start n, min difference, prefix min)",
          (r+m, low, min(prefix) if prefix else None),
          "normalized limiting discriminant",
          disc.LC()/G[0].LC()**(2*(len(G)-1)-2), flush=True)
    bad.update(r+k for k,v in enumerate(prefix) if v <= 0)
    if bad:
        for n in sorted(bad):
            specialized_sturm(r,n,G)
        break
    print("CERTIFIED", r-1, "distinct negative H* roots for every integer n >=", r,
          flush=True)
```
