```python
from math import comb
from fractions import Fraction

def conv(a, b):
    c = {}
    for i, x in a.items():
        for j, y in b.items():
            c[i+j] = c.get(i+j, 0) + x*y
    return c

def power(a, k):
    c = {0: 1}
    for _ in range(k):
        c = conv(c, a)
    return c

# Energies are in units of 4. Threshold l means H >= 4*l.
# The displayed ratios are rounded DOWN in units of 1/10000.
for b in (2, 4, 8, 16, 32):
    k = b
    m = b//2
    multiplicity = [(2 if r else 1)*comb(b, m+r) for r in range(m+1)]
    A = {r*r: w for r, w in enumerate(multiplicity)}
    B = [-b] + [2*r for r in range(1, m+1)]
    D = {r*r: w*B[r] for r, w in enumerate(multiplicity)}
    rest = power(A, k-1)
    signed = conv(rest, D)
    denom = 2**(k*b)
    assert sum(signed.values()) == 0

    # Independent endpoint count: each of the k*b coordinates sees
    # |T|=2*r+1 in 2*binom(b-1,m+r) assignments of its other block bits.
    delta = [0]*(k*m*m + 2)
    for u, w in rest.items():
        for r in range(m):
            count = k*b*4*comb(b-1, m+r)*w
            delta[u+r*r+1] += count
            delta[u+(r+1)**2+1] -= count
    tail = cuts = peak = 0
    arg = None
    for l in range(1, k*m*m+2):
        cuts += delta[l]
        tail -= signed.get(l-1, 0)
        assert cuts == 2*k*tail
        if cuts > peak:
            peak, arg = cuts, l

    G = power(dict(zip(B, multiplicity)), k)
    M = lambda p: Fraction(sum(g**p*w for g, w in G.items()), denom)
    L1 = Fraction(sum(abs(g)*w for g, w in G.items()), denom)
    v = b + Fraction(b*b*comb(b, m), 2**b)
    fourth = Fraction(sum(u**4*w for u, w in zip(B, multiplicity)), 2**b)
    assert M(1) == 0 and M(2) == k*v
    assert M(4) == k*fourth + 3*k*(k-1)*v*v
    assert M(4) <= 4*M(2)**2 and 4*L1**2 >= M(2)
    print("b=k", b, "first maximizing l", arg,
          "floor(10000 max I / b)", 10000*peak//(b*denom),
          "floor(10000 E|G| / b)", 10000*L1//b)
```
