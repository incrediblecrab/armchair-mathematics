```python
from itertools import accumulate
from math import comb, factorial
from time import monotonic

# Coordinate u denotes the positive dyadic (1 + frac(u/S))*2^floor(u/S).
B = 24
S = 1 << B

def dyadic(u):
    e, m = divmod(u, S)
    p = S + m
    z = (p & -p).bit_length() - 1
    e += z - B
    return (p >> z) << max(e, 0), max(-e, 0)

def sign_at(g, u):
    p, s = dyadic(u)
    h = g[-1]
    shift = 0
    for a in reversed(g[:-1]):
        shift += s
        h = (a << shift) - p*h
    return (h > 0) - (h < 0)

def separators(g, old, points):
    d = len(g) - 1
    # Strict outer bounds by Enestrom-Kakeya; all coefficients are positive.
    ratios = [a.bit_length() - b.bit_length() for a, b in zip(g, g[1:])]
    low = (min(ratios) - 2)*S
    high = (max(ratios) + 2)*S
    if points:
        low, high = min(low, points[0]), max(high, points[-1])
    out = [low]
    assert sign_at(g, low) == 1 and sign_at(g, high) == (-1)**d
    for j in range(1, d):
        # The old roots only suggest where to search. Every accepted
        # separator is verified on the NEW polynomial by integer Horner.
        lo, hi = points[j-1:j+1]
        want = (-1)**j
        while hi - lo > 1:
            mid = (lo + hi)//2
            if sign_at(g, mid) == want:
                out.append(mid)
                break
            v = sign_at(old, mid)
            if v == 0:
                return None
            if v == want:
                hi = mid
            else:
                lo = mid
        else:
            return None
    out.append(high)
    assert len(out) == d+1 and all(a < b for a, b in zip(out, out[1:]))
    return out

start = monotonic()
A = [None, [1]]
c = [0, 1]
binom = []
old, points = None, None
last = 0
for n in range(2, 501):
    c = [0] + [c[k-1] + (n-1)*c[k] for k in range(1, n)] + [1]
    D = n-2
    d = D//2
    delta = [0]*n
    H = [0]*(D+1)
    for k in range(1, n):
        gap = n-k
        ck = c[k]
        for j, a in enumerate(A[k]):
            w = ck*a
            H[j] += w
            if gap >= 2:
                delta[j+1] += w
                delta[j+gap] -= w
    A.append(list(accumulate(delta))[:-1])
    H = [a+b for a, b in zip(H, A[n])]
    assert H == H[::-1] and H[0] == factorial(n-1)

    binom.append([comb(D, i) for i in range(d+1)])
    g = H[:d+1]
    for j in range(d):
        row = binom[D-2*j]
        for i in range(1, d-j+1):
            g[j+i] -= g[j]*row[i]
    assert all(a > 0 for a in g)
    if n == 8:
        assert g == [5040, 147518, 416724, 85680]
    if not d:
        continue

    newpoints = separators(g, old, points)
    if newpoints is None:
        print("Separator search inconclusive at n =", n, flush=True)
        from sympy import Poly, Symbol, ZZ
        P = Poly.from_list(g[::-1], Symbol("t"), domain=ZZ)
        Q = P.sqf_part()
        intervals = Q.intervals()
        neg = sum(1 for (l, r), m in intervals if r <= 0)
        print("Exact isolation: degree Q =", Q.degree(), "negative roots =", neg, flush=True)
        if neg != Q.degree():
            a, b = Q, Q.diff()
            left, right = [], []
            while not a.is_zero:
                left.append(int(a.LC() > 0) if False else
                            ("+" if a.LC()*(-1)**a.degree() > 0 else "-"))
                right.append("+" if a.TC() > 0 else "-" if a.TC() < 0 else "0")
                if b.is_zero:
                    break
                r = -a.prem(b if b.LC() > 0 else -b)
                a, b = b, r.primitive()[1]
            print("DEFICIT n =", n, "G ascending =", g,
                  "Sturm signs =", "".join(left), "".join(right), flush=True)
        break
    old, points, last = g, newpoints, n
    if n in (9, 10):
        print("n =", n, "G ascending =", g, "interior witnesses -p/2^s:",
              [dyadic(u) for u in points[1:-1]], flush=True)
    if n % 50 == 0:
        print("through n =", n, "distinct negative gamma roots =", d,
              "seconds =", round(monotonic()-start, 1), flush=True)
    if monotonic()-start > 235:
        break
print("Consecutive alternating-sign certificates through n =", last,
      "final gamma degree =", len(old)-1)
```
