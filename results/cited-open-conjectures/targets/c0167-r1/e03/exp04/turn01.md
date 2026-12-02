```python
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt
import sympy as sp

S = 1 << 28

@cache
def weight(d, e):
    return isqrt(S*S // (d*e))  # floor(S/sqrt(d*e))

@cache
def profiles(k, p, r):
    out = []
    for a, b in product(range(1, k+1), repeat=2):
        for u in range(max(0, a+b-k), min(a, b)+1):
            counts = (k-a-b+u, a-u, b-u, u)
            cells = [(i, n, k-1+p*(i & 1)+r*(i >> 1))
                     for i, n in enumerate(counts) if n]
            internal = sum(n*(n-1)//2 * weight(d, d) for _, n, d in cells)
            internal += sum(n*m*weight(d, e) for i, n, d in cells
                            for j, m, e in cells if i < j)
            out.append((a, b, u, cells, internal))
    return out

def positives(q, k, h, p, r, eps, a, b, c, d, overlap):
    assert q > 1 and q != k and q != h
    # q times the gateway Schur complement, in the coordinates of the hypothesis.
    U, V = 1/(q-k), 1/(q-h)
    z = q*(1-q)
    x = z/p + a+c + a*a*U + c*c*V
    y = z/r + b+d + b*b*U + d*d*V
    w = eps*q + overlap + a*b*U + c*d*V
    det = x*y-w*w
    nt = 1 if det < 0 else (1 + int(det > 0))*int(x+y > 0)
    return int(k > q) + int(h > q) + nt

for p, r in [(1, 1), (2, 3)]:
    for k in range(2, 7):
        counts = dict(strong=0, positive=0, unresolved=0, counterexample=0)
        for h in (k, k+1):
            for A, B in product(profiles(k, p, r), profiles(h, p, r)):
                a, b, u, cells1, internal1 = A
                c, d, v, cells2, internal2 = B
                if a*d == b*c:
                    continue
                cells = cells1 + cells2
                for eps in (0, 1):
                    D, E = a+c+eps*r, b+d+eps*p
                    delta = max(D, E, *(deg for _, _, deg in cells))
                    m = k*(k-1)//2 + h*(h-1)//2 + p*(a+c) + r*(b+d) + eps*p*r
                    lo = internal1 + internal2 + eps*p*r*weight(D, E)
                    lo += sum(n*((p*weight(deg, D) if i & 1 else 0)
                                 + (r*weight(deg, E) if i & 2 else 0))
                              for i, n, deg in cells)
                    # lo/S <= R < (lo+m)/S. Odd numerators avoid both poles.
                    args = k, h, p, r, eps, a, b, c, d, u+v
                    q = F(2*(lo-(S+8*delta-1)//(8*delta))-1, 2*S)
                    if positives(q, *args) < 2:
                        counts["strong"] += 1  # R - (lambda_2+1) > 1/(8 Delta)
                    elif positives(F(2*lo-1, 2*S), *args) < 2:
                        counts["positive"] += 1
                    elif positives(F(2*(lo+m)+1, 2*S), *args) >= 2:
                        counts["counterexample"] += 1
                        print("CERTIFICATE:", args, "overlaps", u, v,
                              "R upper", F(lo+m, S), "q", F(2*(lo+m)+1, 2*S))
                    else:
                        counts["unresolved"] += 1
        print("twins", (p, r), "smaller core", k, counts)

# Exact infinite test: reversed (k-1,1) and (1,k-1) attachments,
# zero overlap on each side, singleton gateways, no gateway edge.
# The resulting graph is k-regular, so R=k+1.
k, x = sp.symbols("k x", positive=True)
for sign in (1, -1):
    B = sp.Matrix([[k-1, 1, 1], [k-1, 1, sign], [k-1, sign, 1]])
    print("A+I quotient, swap sign", sign, ":", sp.factor((x*sp.eye(3)-B).det()))
gap = (k+3-sp.sqrt((k+3)**2-16))/2
print("limit of k times the gap:", sp.limit(k*gap, k, sp.oo))
```
