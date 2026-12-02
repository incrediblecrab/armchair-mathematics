```python
from collections import Counter
from fractions import Fraction
from math import comb, gcd

# Entries of A^{-1} in the bottom row use -A_d.
# For H*=A^{-1}T eliminate the top entry, replacing -A_d by T_d-A_d.
def combine(rank, proper, chow=False):
    out = [0] * (rank + 1 - int(chow))
    for multiplicity, p in proper:
        d = rank - (len(p) - 1)
        assert d >= 1
        m = multiplicity if d % 2 else -multiplicity
        for i, a in enumerate(p):
            for j in range(d + 1 - int(chow)):
                out[i + j] += m * a
    return tuple(out)

def spike(r):
    B = [(1,)]
    for k in range(1, r):
        B.append(combine(k, [(comb(k, j), B[j]) for j in range(k)]))
    W = []  # tip and k whole legs, rank k+1
    for k in range(r - 1):
        proper = [(2**j * comb(k, j), B[j]) for j in range(k + 1)]
        proper += [(comb(k, j), W[j]) for j in range(k)]
        W.append(combine(k + 1, proper))
    odd = combine(r - 1, [(comb(r, j), B[j]) for j in range(r - 1)])
    fixed = [(2**j * comb(r, j), B[j]) for j in range(r - 1)]
    fixed += [(comb(r, j), W[j]) for j in range(r - 1)]
    def H(h):
        return combine(r, fixed + [(2**(r-1) - h, odd), (r*h, B[r-1])], chow=True)
    return H

def gamma(H):
    n = len(H) - 1
    rem, g = list(H), []
    for j in range(n // 2 + 1):
        a = rem[j]
        g.append(a)
        for k in range(n - 2*j + 1):
            rem[j+k] -= a * comb(n - 2*j, k)
    assert not any(rem)
    return tuple(g)

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    content = gcd(*p)
    return [a // content for a in p]

# Every pseudo-division step scales the ordinary remainder by a POSITIVE factor.
def negative_remainder(a, b):
    while len(a) >= len(b):
        shift = len(a) - len(b)
        scale = abs(b[-1])
        q = a[-1] if b[-1] > 0 else -a[-1]
        a = [scale*v for v in a]
        for j, v in enumerate(b):
            a[j+shift] -= q*v
        a = primitive(a)
    return [-v for v in a]

def variations(vals):
    signs = [v > 0 for v in vals if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    a = primitive(p)
    assert a and a[0] != 0
    degree = len(a) - 1
    b = primitive([i*a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        a, b = b, negative_remainder(a, b)
    sf_degree = degree - (len(chain[-1]) - 1)
    left = variations([q[-1] * (-1)**(len(q)-1) for q in chain])
    right = variations([q[0] for q in chain])
    return sf_degree, left, right

def evaluate(p, z):
    v = 0
    for a in reversed(p):
        v = v*z + a
    return v

def separators(g0, gmax):
    d = len(g0) - 1
    assert min(g0[-1], gmax[-1], g0[0], gmax[0]) > 0
    cuts = []
    for z in sorted(-Fraction(2)**k for k in range(-32, 21)):
        if len(cuts) == d - 1:
            break
        sign = (-1)**(d - len(cuts) - 1)
        if all(sign * evaluate(p, z) > 0 for p in (g0, gmax)):
            cuts.append(z)
    return [str(z) for z in cuts] if len(cuts) == d - 1 else None

control = spike(3)
assert (control(0), control(1)) == ((8, 22, 8), (9, 26, 9))
print("Rank-3 H* controls, ascending:", control(0), control(1))

def search():
    total = 0
    for r in range(7, 14):
        H = spike(r)
        limit = 2**(r-1)
        g0, g1 = gamma(H(0)), gamma(H(1))
        delta = tuple(b-a for a, b in zip(g0, g1))
        gmax = gamma(H(limit))
        assert gmax == tuple(a+limit*b for a, b in zip(g0, delta))
        counts = Counter()
        for h in range(limit+1):
            g = tuple(a+h*b for a, b in zip(g0, delta))
            sf, left, right = sturm(g)
            counts[sf, left, right] += 1
            total += 1
            if left-right < sf:
                actual = H(h)
                assert gamma(actual) == g
                print("CANDIDATE r,h:", r, h, "old odd/new Boolean:", limit-h, r*h)
                print("H* ascending:", actual, "gamma ascending:", g)
                print("(square-free degree,V(-inf),V(0)) gamma:", sturm(g),
                      "H*:", sturm(actual))
                return
        print("r =", r, "G0 =", g0, "delta =", delta)
        print("  (square-free degree,V(-inf),V(0)): multiplicity =", dict(counts))
        print("  common endpoint cuts between -infinity and 0:", separators(g0, gmax))
    print("Completed:", total, "parameter pairs; no counterexample.")

search()
```
