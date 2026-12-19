```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

# Start with the O-classes for which W = ker(g-I) is zero.
def polymul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        b >>= 1
    return c

def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a

def irreducible(f):
    n = f.bit_length() - 1
    return all(remainder(f, h) for d in range(1, n // 2 + 1)
               for h in range((1 << d) + 1, 2 << d, 2))

def reciprocal(f):
    return int(bin(f)[2:][::-1], 2)

def companion(f, k):
    h = 1
    for _ in range(k):
        h = polymul(h, f)
    n = h.bit_length() - 1
    return [1 << i for i in range(1, n)] + [h ^ (1 << n)]

def echelon(rows):
    piv = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return piv

def kernel(rows, n):
    piv = echelon(rows)
    basis = []
    for j in range(n):
        if j not in piv:
            x = 1 << j
            for i in sorted(piv):
                if (x & piv[i]).bit_count() & 1:
                    x |= 1 << i
            basis.append(x)
    return basis

@cache
def monomials(n):
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    return [sum(1 << t for t, (i, j) in enumerate(pairs)
                if (x >> i) & (x >> j) & 1) for x in range(1 << n)]

@cache
def block_sign(f, k):
    # A primary block for a self-reciprocal polynomial, or a dual pair.
    g = companion(f, k)
    h = reciprocal(f)
    if f != h:
        shift = len(g)
        g += [x << shift for x in companion(h, k)]
    n = len(g)
    assert len(echelon(a ^ (1 << i) for i, a in enumerate(g))) == n
    M = monomials(n)
    rows = [M[a] ^ M[1 << i] for i, a in enumerate(g)]
    rows += [M[g[i] ^ g[j]] ^ M[(1 << i) ^ (1 << j)]
             for i in range(n) for j in range(i)]
    forms = [0]
    for b in kernel(rows, n * (n + 1) // 2):
        forms += [x ^ b for x in forms]
    signs = set()
    for Q in forms:
        imbalance = sum(1 - 2 * ((Q & v).bit_count() & 1) for v in M)
        if abs(imbalance) == 1 << (n // 2):
            signs.add(1 if imbalance > 0 else -1)
    assert len(signs) == 1
    return signs.pop()

def partitions(n, top):
    if not n:
        yield ()
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def centralizer(q, lam, unitary):
    # Primary centralizer: unipotent radical times GL or unitary factors.
    mult = Counter(lam)
    colsq = sum(sum(k >= j for k in lam) ** 2 for j in range(1, max(lam) + 1))
    c = q ** (colsq - sum(a*a for a in mult.values()))
    for a in mult.values():
        c *= q ** (a * (a - 1) // 2)
        c *= prod(q**j - ((-1)**j if unitary else 1) for j in range(1, a + 1))
    return c

# Each state represents an orthogonal direct sum. Without eigenvalue 1,
# the reciprocal primary partitions determine a single full O-class.
states = [(0, 1, 1)]
for degree in range(2, 11):
    for f in range((1 << degree) + 1, 2 << degree, 2):
        h = reciprocal(f)
        if h < f or not irreducible(f):
            continue
        unitary = h == f
        d = degree // 2 if unitary else degree
        if d > 5:
            continue
        options = [(0, 1, 1)]
        for t in range(1, 5 // d + 1):
            for lam in partitions(t, t):
                options.append((d*t, prod(block_sign(f, k) for k in lam),
                                centralizer(1 << d, lam, unitary)))
        states = [(m+b, s*u, c*v) for m, s, c in states for b, u, v in options
                  if m+b <= 5]

for m in (4, 5):
    for sign in (1, -1):
        omega = (1 << (m*(m-1))) * ((1 << m) - sign) * prod(4**i - 1 for i in range(1, m))
        cs = sorted(c for b, s, c in states if (b, s) == (m, sign))
        assert all((2*omega) % c == 0 for c in cs)
        D0 = sum(2*omega // c for c in cs)
        print("m,sign,degree =", m, sign, (4**m - sign*2**m)//2)
        print("full O centralizer orders (with repetition):", cs)
        print("|Omega|, W=0 count, W=0 proportion, 325*D0-89*|Omega| =",
              omega, D0, Fraction(D0, omega), 325*D0 - 89*omega)
```
