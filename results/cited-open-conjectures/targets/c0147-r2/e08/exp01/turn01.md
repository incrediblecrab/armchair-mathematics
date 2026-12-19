```python
from functools import cache
from collections import Counter
from itertools import zip_longest
from math import comb, factorial
import sympy as sp

@cache
def parts(n, cap=None):
    if n == 0:
        return ((),)
    cap = min(n, n if cap is None else cap)
    return tuple((i,) + p for i in range(cap, 0, -1) for p in parts(n-i, i))

def dominated(x, y):
    d = 0
    for a, b in zip_longest(x, y, fillvalue=0):
        d += b-a
        if d < 0:
            return False
    return True

def interlaces(outer, inner):
    return (len(inner) <= len(outer) <= len(inner)+1 and
            all(outer[i] >= v >= (outer[i+1] if i+1 < len(outer) else 0)
                for i, v in enumerate(inner)))

def leg(p, i, j):
    return sum(r >= j for r in p[i+1:])

def signature(f):
    return tuple(sorted((h, e) for h, e in f.items() if e))

@cache
def cell_factors(p, k, which):
    f = Counter()
    for i, r in enumerate(p):
        for j in range(1, r+1):
            a, l = r-j, leg(p, i, j)
            u, v = a+k*(l+1), a+1+k*l
            if which == "b":       # inverse squared P-norm
                f[u] += 1
                f[v] -= 1
            else:                  # E = product of [v]_q
                f[v] += 1
                f[1] -= 1
    return signature(f)

@cache
def psi(outer, inner, k):
    assert interlaces(outer, inner)
    changed_cols = set()
    for r, s in zip_longest(outer, inner, fillvalue=0):
        changed_cols.update(range(s+1, r+1))
    f = Counter()
    for i, s in enumerate(inner):
        r = outer[i]
        if r == s:
            continue
        for j in range(1, s+1):
            if j in changed_cols:
                continue
            l, L = leg(inner, i, j), leg(outer, i, j)
            f[s-j+k*(l+1)] += 1
            f[s-j+1+k*l] -= 1
            f[r-j+k*(L+1)] -= 1
            f[r-j+1+k*L] += 1
    return signature(f)

@cache
def principal(delta, k):
    p = delta + (0,)*(k-len(delta))
    f = Counter()
    for i in range(k):
        for j in range(i+1, k):
            f[p[i]-p[j]+j-i] += 1
            f[j-i] -= 1
    return sum(i*v for i, v in enumerate(p)), signature(f)

@cache
def skew_jt(lam, delta):
    # Coefficients in the h-product expansion of the skew Schur function.
    n, d = len(lam), sum(lam)-sum(delta)
    v = delta + (0,)*(n-len(delta))
    out = Counter()
    def visit(i, mask, left, beta, sign):
        if i == n:
            assert left == 0
            out[tuple(sorted(beta, reverse=True))] += sign
            return
        for j in range(n):
            if mask & (1 << j):
                continue
            h = lam[i]-v[j]-i+j
            if 0 <= h <= left:
                sg = -sign if (mask >> (j+1)).bit_count() % 2 else sign
                visit(i+1, mask | (1 << j), left-h, beta+((h,) if h else ()), sg)
    visit(0, 0, d, (), 1)
    return tuple((p, v) for p, v in out.items() if v)

def degree(mu, k):
    return sum(r*(r-1)//2 + (k*(i+1)-1)*r for i, r in enumerate(mu))

def rectangles_minus(k, m, j):
    for missing in parts(j, m):
        if len(missing) <= k:
            padded = missing + (0,)*(k-len(missing))
            yield tuple(v for h in reversed(padded) if (v := m-h))

def scan(k, m):
    km = k*m
    Dmax = max(degree((km-3,)+p, k) for s in range(5)
               for p in parts(s+3, km-3))
    nmax, L = km+4, k+4
    # (2.5) in L variables and the Schur alternant bound the numerator's
    # coefficient l1 norm by L! (2L)^n. Convolve with (1-q)^(-n).
    bound = factorial(L)*(2*L)**nmax*comb(Dmax+nmax, nmax)
    nb = (bound.bit_length()+2+7)//8
    W = 8*nb
    B = 1 << W
    N = Dmax+1
    mask = (1 << (W*N))-1

    def scale(v, factors):
        # Evaluate products of (1-q^h)^e at q=B modulo B^N.
        # Negative exponents use the exact finite geometric inverse.
        v &= mask
        if not v:
            return 0
        for h, e in factors:
            if h >= N:
                continue
            shift = W*h
            if e > 0:
                for _ in range(e):
                    v = (v - (v << shift)) & mask
            else:
                for _ in range(-e):
                    s = shift
                    while s < W*N:
                        v = (v + (v << s)) & mask
                        s *= 2
        return v

    @cache
    def mon(eta, beta):
        # [m_beta]P_eta by one-letter horizontal-strip branching.
        assert sum(eta) == sum(beta)
        if eta == beta:
            return 1
        if not dominated(beta, eta):
            return 0
        rest = beta[1:]
        return sum(scale(mon(z, rest), psi(eta, z, k))
                   for z in parts(sum(rest)) if interlaces(eta, z)) & mask

    @cache
    def pairing(eta, jt):
        # <s_skew,P_eta>_Hall since h_beta is dual to m_beta.
        return sum(c*mon(eta, beta) for beta, c in jt) & mask

    def decode(v, D):
        s = v.to_bytes(nb*N, 'little')
        carry = 0
        out = []
        for i in range(N):
            t = int.from_bytes(s[nb*i:nb*(i+1)], 'little') + carry
            carry = int(t >= B//2)
            out.append(t-carry*B)
        assert not any(out[D+1:])
        out = out[:D+1]
        assert out == out[::-1]
        return out

    totals = Counter()
    neg = []
    tails = [p for s in range(5) for p in parts(s, m)]
    if (k, m) == (3, 4):
        tails.remove((2,))
        tails.insert(0, (2,))
    for sigma in tails:
        lam = (m,)*k + sigma
        prev = {}
        for j in range(4):
            a = km-j
            deltas = [(principal(delta, k), skew_jt(lam, delta))
                      for delta in rectangles_minus(k, m, j)]
            level = {}
            for eta in parts(sum(sigma)+j):
                rhs = 0
                for (offset, fs), jt in deltas:
                    rhs += scale(pairing(eta, jt), fs) << (W*offset)
                rhs = scale(rhs, cell_factors(eta, k, "b"))
                for rho, v in prev.items():
                    if interlaces(rho, eta):
                        rhs -= scale(v, psi(rho, eta, k))
                rhs &= mask
                mu = (a,)+eta
                if (eta and eta[0] > a) or not dominated(lam, mu):
                    assert rhs == 0, (k, lam, mu)
                    continue
                if rhs:
                    level[mu] = rhs
                if j != 3:
                    continue
                D = degree(mu, k)
                cs = decode(scale(rhs, cell_factors(mu, k, "E")), D)
                totals["pairs"] += 1
                totals["slots"] += len(cs)
                totals["positive_slots"] += sum(x > 0 for x in cs)
                totneg = sum(x < 0 for x in cs)
                totals["negative_slots"] += totneg
                if totneg:
                    d = next(i for i, x in enumerate(cs) if x < 0)
                    neg.append((mu, lam, k, d, cs[d]))
                nz = [i for i, x in enumerate(cs) if x]
                if not nz:
                    totals["zero_polynomials"] += 1
                else:
                    totals["nonzero_polynomials"] += 1
                    totals["gapped_supports"] += (len(nz) != nz[-1]-nz[0]+1)
                if (k, mu, lam) == (3, (9,3,2), (4,4,4,2)):
                    q = sp.Symbol("q")
                    poly = sp.Poly.from_list(cs[::-1], q)
                    print("SEED D, support, first six on support, middle:",
                          D, (nz[0], nz[-1]) if nz else None,
                          cs[nz[0]:nz[0]+6] if nz else [], cs[D//2], flush=True)
                    print("SEED factorization:", sp.factor_list(poly.as_expr()), flush=True)
            prev.update(level)
    mon.cache_clear()
    pairing.cache_clear()
    return totals, neg

groups = [(3,4)] + [(k,m) for k in (2,3,4) for m in range(2,7) if (k,m) != (3,4)]
total = Counter()
candidates = []
for k, m in groups:
    counts, bad = scan(k, m)
    print("GROUP", k, m, dict(counts), "first negative:", bad[:1], flush=True)
    total.update(counts)
    candidates.extend(bad)
print("TOTAL", dict(total), "negative candidates:", candidates[:5], flush=True)
```
