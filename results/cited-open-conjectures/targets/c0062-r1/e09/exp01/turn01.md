```python
from functools import cache
from itertools import combinations, zip_longest
from collections import Counter
import sympy as sp

# Polynomials are tuples of integer coefficients, constant term first.
def times_bin(p, h):
    if not p:
        return ()
    v = list(p) + [0]*h
    for i, x in enumerate(p):
        v[i+h] -= x
    return tuple(v)

def over_bin(p, h):
    if not p:
        return ()
    assert len(p) > h, ("inexact division", h, len(p))
    v = list(p)
    for i in range(h, len(v)):
        v[i] += v[i-h]
    assert not any(v[-h:]), ("nonzero remainder", h, v[-h:])
    return tuple(v[:-h])

def times_bracket(p, h):
    return p if h == 1 else over_bin(times_bin(p, h), 1)

def over_bracket(p, h):
    return p if h == 1 else over_bin(times_bin(p, 1), h)

def weighted(terms):
    # Sum sign*p*prod_h(1-t^h)^e[h] over a common denominator.
    den = Counter()
    for _, _, e in terms:
        for h, m in e.items():
            den[h] = max(den[h], -m)
    v = []
    for sign, p, e in terms:
        for h in den.keys() | e.keys():
            for _ in range(den[h] + e[h]):
                p = times_bin(p, h)
        if len(p) > len(v):
            v.extend([0]*(len(p)-len(v)))
        for i, x in enumerate(p):
            v[i] += sign*x
    while v and v[-1] == 0:
        v.pop()
    p = tuple(v)
    for h, m in den.items():
        for _ in range(m):
            p = over_bin(p, h)
    return p

def parts(n, w, l):
    if not l:
        if n == 0:
            yield ()
        return
    for j in range(min(w, n-l+1), 0, -1):
        for tail in parts(n-j, j, l-1):
            yield (j,) + tail

def complement(s, w, N):
    return tuple(x for j in reversed(s+(0,)*(N-len(s))) if (x := w-j))

@cache
def dominates(s, u):
    bal = 0
    for x, y in zip_longest(s, u, fillvalue=0):
        bal += x-y
        if bal < 0:
            return False
    return bal == 0

@cache
def cols(s):
    return tuple(sum(i >= j for i in s) for j in range(1, max(s, default=0)+1))

@cache
def hooks(s, k):
    return tuple(k*(w-j-1) + cols(s)[j]-i
                 for i, w in enumerate(s) for j in range(w))

@cache
def Fexp(s, k):
    c = Counter(hooks(s, k))
    c[1] -= sum(s)
    return c

@cache
def diagonal(s, k):
    p = (1,)
    for h in hooks(s, k):
        p = times_bracket(p, h)
    return p

@cache
def up(u, l, N):
    row = u + (0,)*(N-len(u))
    ans = []
    for ix in combinations(range(N), l):
        v = list(row)
        for i in ix:
            v[i] += 1
        if all(x >= y for x, y in zip(v, v[1:])):
            ans.append(tuple(x for x in v if x))
    return ans

@cache
def down(s, l):
    ans = []
    for ix in combinations(range(len(s)), l):
        v = list(s)
        for i in ix:
            v[i] -= 1
        if all(x >= y for x, y in zip(v, v[1:])):
            ans.append(tuple(x for x in v if x))
    return ans

@cache
def pieri(v, u, k):
    # psi'_{v/u} = product b_v(box)/b_u(box) on changed columns
    # minus changed rows. k=None means q=0; otherwise q=t^k.
    row = u + (0,)*(len(v)-len(u))
    changed = {w-1 for i, w in enumerate(v) if w != row[i]}
    c = Counter()
    for i, w in enumerate(u):
        if w != v[i]:
            continue
        for j in changed:
            if j >= w:
                continue
            for s, sign in ((v, 1), (u, -1)):
                arm, leg = s[i]-j-1, cols(s)[j]-i-1
                if k is None:
                    if arm == 0:
                        c[leg+1] += sign
                else:
                    c[k*arm+leg+1] += sign
                    c[k*(arm+1)+leg] -= sign
    return c

@cache
def seed(s, mu, k):
    if not dominates(s, mu):
        return ()
    if s == mu:
        return diagonal(s, k)
    l = len(s)
    u = tuple(x-1 for x in s if x > 1)
    terms = []
    for eta in down(mu, l):
        p = seed(u, eta, k)
        if p:
            e = Fexp(s, k).copy()
            e.subtract(Fexp(u, k))
            e.update(pieri(mu, eta, None))
            terms.append((1, p, e))
    # e_l P_u has top term P_s with coefficient one.
    for v in up(u, l, len(mu)):
        if v == s or not dominates(v, mu):
            continue
        assert dominates(s, v)
        p = seed(v, mu, k)
        if p:
            e = Fexp(s, k).copy()
            e.subtract(Fexp(v, k))
            e.update(pieri(v, u, k))
            terms.append((-1, p, e))
    return weighted(terms)

def nstat(s):
    return sum(i*w for i, w in enumerate(s))

def primitive_remainder(p, m):
    t = sp.Symbol("t")
    f = list(reversed(sp.Poly(sp.cyclotomic_poly(m, t), t).all_coeffs()))
    f = list(map(int, f))
    v = list(p)
    for i in range(len(v)-len(f), -1, -1):
        b = v[i+len(f)-1]
        for j, a in enumerate(f):
            v[i+j] -= b*a
    return tuple(v[:len(f)-1])

for a, r in ((4,4), (4,5), (5,3)):
    N = r+3
    s = (a,a)+(1,)*r
    sc = complement(s, a, N)
    targets = [u for u in parts(sum(s), a, N) if dominates(s, u)]
    print("seed/reflection/target count:", s, sc, len(targets), flush=True)
    for k in (2,7,13,31):
        pos = neg = gaps = monic = correct_degree = cyclo = 0
        low, high = [], []
        for u in targets:
            uc = complement(u, a, N)
            p = seed(s, u, k)
            if (a,r) == (4,4):
                cyclo += not any(primitive_remainder(p, 3*k+6))
            v = p
            for h in hooks(sc, k):
                v = times_bracket(v, h)
            for h in hooks(s, k):
                v = over_bracket(v, h)
            inds = [i for i,x in enumerate(v) if x]
            assert inds, ("identically zero", sc, uc, k)
            lo, hi = inds[0], inds[-1]
            low.append(lo)
            high.append(hi)
            pos += sum(x > 0 for x in v)
            neg += sum(x < 0 for x in v)
            gaps += hi-lo+1-len(inds)
            monic += v[-1] == 1
            correct_degree += hi == k*nstat(cols(sc)) + nstat(uc)
            if any(x < 0 for x in v):
                d = next(i for i,x in enumerate(v) if x < 0)
                print("CANDIDATE", sc, uc, k, d, v[d], flush=True)
            if (a,r,u) == (4,4,(3,2,2,2,1,1,1)):
                d = (lo+hi)//2
                print("motivating pair: k, support ends, d, [t^d], A(1):",
                      k, (lo,hi), d, v[d], sum(v), flush=True)
        print("k, positive terms, negatives, internal zeros, monic, predicted degree,"
              " min/max valuation, min/max degree, Phi check:",
              k, pos, neg, gaps, monic, correct_degree,
              (min(low),max(low)), (min(high),max(high)),
              cyclo if (a,r)==(4,4) else "-", flush=True)
```
