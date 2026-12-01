```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, gcd, lcm, prod
import numpy as np
import sympy as sp

# Bit i-1 represents the nonzero binary vector i.
lines = sorted({sum(1 << (v-1) for v in (i, j, i ^ j))
                for i in range(1, 16) for j in range(1, i)})
planes = [sum(1 << (v-1) for v in range(1, 16)
              if (v & h).bit_count() % 2 == 0) for h in range(1, 16)]
assert len(lines) == 35 and len(set(planes)) == 15

tables = []
for plane in planes:
    ls = [l for l in lines if l & plane == l]
    tab = {}
    s = plane
    while True:
        sec = [(l & s).bit_count() for l in ls if (l & s).bit_count() >= 2]
        p, L, I = s.bit_count(), len(sec), sum(sec)
        b = int(not any(s & l == s for l in ls))
        tab[s] = (p, L, I, b, b*p, b*L, b*I)
        if not s:
            break
        s = (s-1) & plane
    tables.append(tab)

frequency, rep = Counter(), {}
for K in range(1 << 15):
    if any(K & h == K for h in planes):
        continue
    P, L, I, B, BP, BL, BI = map(sum, zip(*(a[K & h] for a, h in zip(tables, planes))))
    assert P == 7*K.bit_count() and L % 3 == I % 3 == 0
    f = (1, P//7, L//3, I//3, B, BP, BL, BI)
    frequency[f] += 1
    rep.setdefault(f, K)
assert sum(frequency.values()) == 31232
print("binary spanning subsets, distinct proper-core flag vectors:",
      sum(frequency.values()), len(rep), flush=True)

@cache
def G(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return G(q, n-1, k-1) + q**k * G(q, n-1, k)

@cache
def weight(e, final=False):
    # Gamma coordinates of (-1)^(e+1) [e+1], or [e] for the final jump.
    n = e - int(final)
    return tuple((-1)**(e+1+i)*comb(n-i, i) for i in range(n//2+1))

def addmul(out, a, b, scale=1):
    for i, x in enumerate(a):
        u = scale*x
        for j, y in enumerate(b):
            out[i+j] += u*y

def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    addmul(out, a, b)
    return tuple(out)

@cache
def suffix(q, d, c):
    # After leaving the core, d and c are the remaining core and branch
    # dimensions. Each larger flat is counted by extending its graph map.
    n = d + sum(c)
    assert n > 0
    out = list(weight(n, True))
    for v in product(*(range(h+1) for h in c)):
        V = sum(v)
        cc = tuple(sorted(h-j for h, j in zip(c, v) if h > j))
        ways = prod(G(q, h, j) for h, j in zip(c, v))
        for s in range(d+1):
            e = s+V
            if 0 < e < n:
                N = G(q, d, s)*ways*q**((d-s)*V)
                addmul(out, weight(e), suffix(q, d-s, cc), N)
    return tuple(out)

def columns(q, branches):
    C = []
    for u in range(5):
        d = 4-u
        a = list(suffix(q, d, branches))
        # Remove first jumps that stay inside the core.
        for s in range(1, d+1):
            addmul(a, weight(s), suffix(q, d-s, branches), -G(q, d, s))
        C.append(a)
    out = [[0]*len(C[0]) for _ in range(8)]
    for mask in range(16):
        w, last = (1,), 0
        for u in range(1, 5):
            if mask & (1 << (u-1)):
                w = mul(w, weight(u-last))
                last = u
        # Appending rank four to a core flag changes no multiplicity.
        addmul(out[mask & 7], w, C[last])
    return tuple(zip(*out))

def polynomial(cols, f):
    return tuple(sum(x*y for x, y in zip(row, f)) for row in cols)

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if p:
        g = gcd(*p)
        if g > 1:
            p = [v//g for v in p]
    return p

def negrem(a, b):
    # Pseudo-division with positive scaling preserves Sturm signs.
    r = list(a)
    while len(r) >= len(b):
        k = len(r)-len(b)
        g = gcd(r[-1], b[-1])
        u, v = abs(b[-1])//g, r[-1]//g * (1 if b[-1] > 0 else -1)
        r = [u*x for x in r]
        for j, x in enumerate(b):
            r[k+j] -= v*x
        r = primitive(r)
    return [-x for x in r]

def variations(vals):
    signs = [x > 0 for x in vals if x]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    a = primitive(p)
    assert len(a) > 1 and a[0] != 0
    seq = [a, primitive(i*a[i] for i in range(1, len(a)))]
    while True:
        rem = negrem(seq[-2], seq[-1])
        if not rem:
            break
        seq.append(rem)
    vm = variations(s[-1]*(-1)**(len(s)-1) for s in seq)
    v0 = variations(s[0] for s in seq)
    vp = variations(s[-1] for s in seq)
    return (len(a)-len(seq[-1]), vm-vp, vm-v0), (vm, v0, vp)

patterns = {r: [b for k in (2, 3)
                for b in combinations_with_replacement(range(1, r-4), k)
                if sum(b) == r-4 and b[0] != b[-1]] for r in range(9, 18)}
full = (1, 15, 35, 105, 15, 105, 105, 315)
basis = (1, 4, 6, 12, 4, 12, 12, 24)
assert full in rep and basis in rep
binary_bad = []
for r, bs in patterns.items():
    m = (r-1)//2
    for b in bs:
        cols = columns(2, b)
        assert polynomial(cols, full) == suffix(2, 4, b)
        for f, K in rep.items():
            p = polynomial(cols, f)
            counts, ends = sturm(p)
            if counts != (m, m, m):
                binary_bad.append((r, b, K, f, p, counts, ends))
            if r == 9 and b == (2, 3) and f == basis:
                print("basis K={1,2,4,8}, q=2, b=(2,3): gamma ascending, "
                      "Sturm variations at -inf,0,+inf:", p, ends)
    print("binary rank, patterns, exact Sturm tests:", r, len(bs), len(bs)*len(rep),
          flush=True)
print("binary exceptions (sqfree degree, all-real count, negative count):",
      len(binary_bad), binary_bad[:3], flush=True)

def virtual(q):
    N, A = q*q+q+1, (q+1)*(q*q+1)
    profiles = []
    for b, p, L, I in ([(0, 0, 0, 0), (0, 1, 0, 0), (0, 2, 1, 2),
                          (0, q+1, 1, q+1)] +
                        [(1, Fraction(N*j, q+1), N*int(j >= 2), N*j*int(j >= 2))
                         for j in (0, 1, 2, q+1)]):
        f = (1, Fraction(A, N)*p, Fraction(A, q+1)*L, Fraction(A, q+1)*I,
             A*b, A*b*p, A*b*L, A*b*I)
        den = lcm(*(x.denominator for x in f))
        profiles.append(tuple(int(x*den) for x in f))
    return profiles

def at_minus(p, z):
    a, b = -z.numerator, z.denominator
    x, B = p[-1], 1
    for c in p[-2::-1]:
        B *= b
        x = a*x+B*c
    return x

def verify(ps, seps):
    return (len(seps) == len(ps[0])-2 and
            all(0 < s for s in seps) and all(a < b for a, b in zip(seps, seps[1:])) and
            all(p[0] > 0 and p[-1] > 0 and
                all((-1)**i*at_minus(p, s) > 0 for i, s in enumerate(seps, 1))
                for p in ps))

def separators(ps):
    m = len(ps[0])-1
    for j, p in enumerate(ps):
        if p[0] <= 0 or p[-1] <= 0:
            return None, ("endpoint", j, (p[0] > 0)-(p[0] < 0),
                          (p[-1] > 0)-(p[-1] < 0))
    # Floating roots only propose rationals. A pass requires exact integer signs.
    roots = [np.roots([float(v/max(p)) for v in p[::-1]]) for p in ps]
    if all(all(abs(z.imag) < 1e-8 and z.real < 0 for z in rr) for rr in roots):
        rr = np.sort(-np.real(roots), axis=1)
        ss = []
        for i in range(m-1):
            lo, hi = max(rr[:, i]), min(rr[:, i+1])
            if not lo < hi:
                break
            mid = Fraction(float((lo+hi)/2))
            for bound in (8, 32, 256, 4096, 10**8, mid.denominator):
                s = mid.limit_denominator(bound)
                if lo < s < hi:
                    ss.append(s)
                    break
        if verify(ps, ss):
            return ss, None
    # Distinguish an actual separator failure from a bad numerical proposal.
    for j, p in enumerate(ps):
        counts, _ = sturm(p)
        if counts != (m, m, m):
            return None, ("individual", j, counts)
    z = sp.Symbol('z')
    exprs = [sp.Poly.from_list([v*(-1)**i for i, v in enumerate(p)][::-1],
                               gens=z).as_expr() for p in ps]
    iso = sp.polys.polytools.intervals(exprs, strict=True)
    locs = [[i for i, (_, ids) in enumerate(iso) if j in ids] for j in range(8)]
    assert all(len(rr) == m for rr in locs)
    ss = []
    for i in range(m-1):
        a = max(range(8), key=lambda j: locs[j][i])
        b = min(range(8), key=lambda j: locs[j][i+1])
        L, R = locs[a][i], locs[b][i+1]
        if L >= R:
            return None, ("overlap", i+1, a, b)
        ss.append(Fraction((iso[L][0][1]+iso[R][0][0])/2))
    assert verify(ps, ss)
    return ss, None

for q in (3, 4, 5, 8):
    fs = virtual(q)
    passed = Counter()
    failures, examples = Counter(), {}
    for r, bs in patterns.items():
        for b in bs:
            cols = columns(q, b)
            ps = [polynomial(cols, f) for f in fs]
            ss, reason = separators(ps)
            if reason is None:
                passed[r] += 1
                if b == (2, 3):
                    minima = [min((-1)**i*at_minus(p, s) for p in ps)
                              for i, s in enumerate(ss, 1)]
                    print("virtual q, b, common t-separators, minimum signed cleared values:",
                          q, b, [str(-s) for s in ss], minima)
            else:
                failures[reason] += 1
                examples.setdefault(reason, (r, b))
    print("virtual q, passes by rank, failures with first pattern:",
          q, dict(passed), [(k, n, examples[k]) for k, n in failures.items()],
          flush=True)
```
