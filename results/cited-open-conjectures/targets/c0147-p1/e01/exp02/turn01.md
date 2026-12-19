```python
from collections import Counter
from functools import cache
from itertools import product

# Integer polynomials, lowest degree first; [] denotes zero.
def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p

def add_to(p, v, sign=1):
    if len(p) < len(v):
        p.extend([0] * (len(v) - len(p)))
    for i, x in enumerate(v):
        p[i] += sign * x

def times_bin(p, r):
    if not p:
        return []
    v = p + [0] * r
    for i, x in enumerate(p):
        v[i + r] -= x
    return v

def divide_bin(p, r):
    if not p:
        return []
    v = p.copy()
    for i in range(r, len(v)):
        v[i] += v[i-r]
    assert len(v) > r and not any(v[-r:]), ("inexact division", r)
    return v[:-r]

def times_qint(p, r):
    return p if r == 1 else divide_bin(times_bin(p, r), 1)

def prefixes(lam, rows, size):
    deficit = sum(lam[:rows]) - size
    assert 0 <= deficit <= 3
    for ds in product(range(deficit + 1), repeat=rows):
        if sum(ds) == deficit:
            z = tuple(x-d for x, d in zip(lam, ds)) + (0,) * (5-rows)
            if all(a >= b for a, b in zip(z, z[1:])):
                yield z

@cache
def pair_strip(outer, inner):
    # Intermediate shape eta interlaces both. Each eta_i is independent
    # within [lo,hi], and its contribution to the q-degree is outer_i-eta_i.
    shift, lengths = 0, []
    for i, x in enumerate(outer):
        lo = max(inner[i], outer[i+1] if i+1 < len(outer) else 0)
        hi = min(x, inner[i-1]) if i else x
        if lo > hi:
            return None
        shift += x-hi
        lengths.append(hi-lo+1)
    return shift, lengths

def h_monomial(lam, tau):
    H = []
    for a in prefixes(lam, 2, tau[0]):
        for b in prefixes(lam, 4, tau[0]+tau[1]):
            strips = (pair_strip(a, (0,)*5), pair_strip(b, a), pair_strip(lam, b))
            if None in strips:
                continue
            shift = sum(s for s, _ in strips)
            p = [1]
            for _, lengths in strips:
                for r in lengths:
                    p = times_qint(p, r)
            add_to(H, [0]*shift + p)
    return trim(H)

@cache
def psi(outer, inner):
    # Exponents of (1-q^r) in (22) at t=q^2, for a horizontal strip.
    e = Counter()
    for i, width in enumerate(inner):
        if outer[i] == width:
            continue
        for j in range(1, width+1):
            leg = sum(w >= j for w in inner[i+1:])
            if leg != sum(w >= j for w in outer[i+1:]):
                continue
            u = width-j+1+2*leg
            v = outer[i]-j+1+2*leg
            e.update((u+1, v))
            e.subtract((u, v+1))
    return e

def hooks(shape):
    return Counter(w-j+1+2*sum(x >= j for x in shape[i+1:])
                   for i, w in enumerate(shape) for j in range(1, w+1))

def rational_sum(terms):
    # Terms are sign * p * prod_r (1-q^r)^e[r].
    den = Counter()
    for _, _, e in terms:
        for r, k in e.items():
            if k < 0:
                den[r] = max(den[r], -k)
    out = []
    for sign, p, e in terms:
        powers = den.copy()
        powers.update(e)
        for r, k in powers.items():
            assert k >= 0
            for _ in range(k):
                p = times_bin(p, r)
        add_to(out, p, sign)
    trim(out)
    for r, k in den.items():
        for _ in range(k):
            out = divide_bin(out, r)
    return out

def run(m):
    lam = tuple(range(m+2, m-3, -1))
    beta = (2*m+3, 2*m-1, m-2)
    shapes = [(beta[0]-i, beta[1]+i-j, beta[2]+j)
              for i, j in product(range(4), repeat=2)]
    shapes = sorted((s for s in shapes if s[0] >= s[1] >= s[2]), reverse=True)
    B = {s: hooks(s) for s in shapes}
    F = {}
    for tau in shapes:
        p = h_monomial(lam, tau)
        if tau == beta:
            assert p == [0]*(2*m) + times_qint([1, 2, 1], m-1)
        for r, k in B[tau].items():
            for _ in range(k):
                p = times_qint(p, r)
        terms = [(1, p, Counter())]
        # Eliminate directly in normalized coordinates F_s=B_s [P_s]H,
        # B_s=prod_cells [arm+1+2leg]_q. B_tau/B_s has no (1-q)^n factor.
        for s, Fs in F.items():
            if not Fs or s[0] < tau[0] or s[2] > tau[2]:
                continue
            for u in range(max(s[1], tau[0]), s[0]+1):
                v = tau[0]+tau[1]-u
                if not (s[2] <= v <= min(s[1], tau[0])):
                    continue
                mid = (u, v, 0)
                e = B[tau].copy()
                e.subtract(B[s])
                e.update(psi(mid, (tau[0], 0, 0)))
                e.update(psi(s, mid))
                terms.append((-1, Fs, e))
        f = rational_sum(terms)
        D = sum(tau) + sum((r-1)*k for r, k in B[tau].items())
        assert len(f) <= D+1
        padded = f + [0]*(D+1-len(f))
        assert padded == padded[::-1], ("reciprocity", m, tau)
        F[tau] = f

    for h in (1, 2, 3):
        mu = (beta[0]-h, beta[1], beta[2]+h)
        f = F[mu]
        if not f:
            print(m, h, "identically zero")
            continue
        lo = next(i for i, x in enumerate(f) if x)
        neg = next(((i,x) for i,x in enumerate(f) if x < 0), None)
        print(m, h, "support endpoints", (lo, len(f)-1),
              "min on interval", min(f[lo:]), "first coefficients", f[lo:lo+3],
              "N(1)", sum(f), "first negative", neg, flush=True)
        if neg:
            print("CERTIFICATE: k=2 lambda=", lam, "mu=", mu, "degree,value=", neg)
        if (m, h) == (3, 1):
            from sympy import Poly, symbols
            q = symbols("q")
            print("sample factorization:",
                  [(g.as_expr(), e) for g, e in Poly.from_list(f[::-1], q).factor_list()[1]])

for m in range(3, 11):
    run(m)
```
