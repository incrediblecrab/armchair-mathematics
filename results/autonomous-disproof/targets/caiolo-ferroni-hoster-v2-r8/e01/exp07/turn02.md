```python
from itertools import accumulate
from math import comb, factorial
from fractions import Fraction
from time import monotonic

def sign(v):
    return (v > 0) - (v < 0)

def grid_certificate(g, k):
    # Evaluate Gamma(-u * 2**s) by integer Horner evaluation.
    ratios = [a.bit_length() - b.bit_length() for a, b in zip(g, g[1:])]
    m = 1 << k
    last = sign(g[0])
    witnesses = [(0, last)]
    for e in range(min(ratios)-2, max(ratios)+3):
        s = e-k
        for u in range(m, 2*m):
            v = g[-1]
            if s >= 0:
                p = u << s
                for a in reversed(g[:-1]):
                    v = a - p*v
            else:
                for i, a in enumerate(reversed(g[:-1]), 1):
                    v = (a << (-s*i)) - u*v
            t = sign(v)
            if t and t != last:
                last = t
                witnesses.append((Fraction(-(u << max(s, 0)), 1 << max(-s, 0)), t))
    end = (-1)**(len(g)-1) * sign(g[-1])
    if end != last:
        witnesses.append(("-infinity", end))
    return witnesses

def sturm(g):
    import sympy as sp
    z = sp.Symbol("z")
    Q = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ).sqf_part()
    A, B = Q, Q.diff()
    chain = [A]
    while not B.is_zero:
        chain.append(B)
        R = A.prem(B)
        if R.is_zero:
            break
        power = A.degree() - B.degree() + 1
        R = -R if B.LC() > 0 or power % 2 == 0 else R
        A, B = B, R.primitive()[1]
    left = [int(sp.sign(p.LC())) * (-1)**p.degree() for p in chain]
    right = [int(sp.sign(p.TC())) for p in chain]
    def V(s):
        s = [a for a in s if a]
        return sum(a != b for a, b in zip(s, s[1:]))
    return Q.degree(), left, right, V(left)-V(right)

start = monotonic()
T, c = [None, [1]], [0, 1]
checked = total_distinct = 0
for n in range(2, 193):
    c = [0] + [c[b-1] + ((n-1)*c[b] if b < n else 0) for b in range(1, n+1)]
    delta, H = [0]*n, [0]*(n-1)
    for b in range(1, n):
        for j, v in enumerate(T[b]):
            w = c[b]*v
            H[j] += w
            if n-b >= 2:
                delta[j+1] += w
                delta[j+n-b] -= w
    T.append(list(accumulate(delta))[:n-1])
    H = [a+b for a, b in zip(H, T[n])]
    d = n-2
    assert H == H[::-1] and H[0] == factorial(n-1)
    g = []
    for k in range(d//2+1):
        g.append(H[k] - sum(g[j]*comb(d-2*j, k-j) for j in range(k)))
    if n == 8:
        assert g == [14*a for a in (360, 10537, 29766, 6120)]
    if n < 9:
        continue
    assert all(a > 0 for a in g)
    for k in range(2, 8):
        W = grid_certificate(g, k)
        if len(W)-1 == len(g)-1:
            count = len(W)-1
            break
    else:
        print("Checking unresolved grid by Sturm at n =", n, flush=True)
        qdeg, left, right, count = sturm(g)
        if count < qdeg:
            print("DEFICIT: n =", n, "Gamma ascending =", g,
                  "square-free degree =", qdeg, "Sturm signs =", left, right,
                  "distinct negative roots =", count, flush=True)
            break
    checked += 1
    total_distinct += count
    if n in (9, 10):
        print("n =", n, "Gamma ascending =", g, "alternating witnesses =", W, flush=True)
    if n % 32 == 0 or monotonic()-start > 185:
        print("Certified through n =", n, "cases =", checked,
              "sum of distinct negative gamma-root counts =", total_distinct, flush=True)
    if monotonic()-start > 185:
        break
print("Cases certified starting at n=9:", checked, flush=True)
```
