```python
from itertools import product
from math import comb
from collections import Counter

# Keep the same 75 multiplicity triples, but test all integer L >= 1
# using that each Ehrhart and numerator coefficient has degree <= p+q in L.
def prefix_table(p, q, b, L):
    d = p + q + b + 2
    E = []
    for m in range(d + 1):
        s = rsum = jsum = 0
        for j in range(m + 1):
            r = m - j
            w = (1 + L*r + j)**p * (1 + r + L*j)**q * (1 + j)**b
            s += w
            rsum += r*w
            jsum += j*w
        E.append(((1+m)*s, rsum, jsum))  # coefficients of 1, X-1, Y-1
    kernel = []
    for k in range(d + 1):
        kernel.append((-1)**k * comb(d+1, k) - (kernel[-1] if k else 0))
    return [tuple(sum(kernel[i-m]*E[m][c] for m in range(i+1))
                  for c in range(3)) for i in range(d+1)]

def newton(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [y-x for x, y in zip(vals, vals[1:])]
    return out

def shift(poly):
    return [a+b for a, b in zip(poly, poly[1:])] + poly[-1:]

def excludes_root(root, tail):
    # root's sign may differ from h*(-1) by the harmless factor (-1)^d.
    for sign in (1, -1):
        if sign*root[0][0] > 0 and all(
            sign*a >= 0 for col in root for a in (col if tail else col[:1])
        ):
            return True
    return False

def certify(P, tail):
    d = len(P)-1
    root = P[-1]
    # The prefix and suffix expressions for q_i differ by (-1)^(i+d) P_d.
    for i, row in enumerate(P[:-1]):
        if all(a >= 0 for col in row for a in (col if tail else col[:1])):
            continue
        sign = (-1)**(i+d)
        if all(a-sign*z >= 0 for col, rc in zip(row, root)
               for a, z in zip(col if tail else col[:1], rc)):
            continue
        return "root sign" if excludes_root(root, tail) else None
    return "quotient sign"

tails = Counter()
pointwise = Counter()
unresolved_points = []
unresolved_tails = []
for p, q, b in product((4, 8, 12, 16, 20), (4, 8, 12, 16, 20), (0, 2, 6)):
    n = p + q
    vals = [prefix_table(p, q, b, L) for L in range(1, n+2)]
    P = [[newton([v[i][c] for v in vals]) for c in range(3)]
         for i in range(len(vals[0]))]
    for L0 in range(1, 65):
        # f(L0+s) = sum_k Delta^k f(L0) binom(s,k) for every integer s>=0.
        cert = certify(P, True)
        if cert:
            tails[L0, cert] += 1
            break
        cert = certify(P, False)
        if cert:
            pointwise[cert] += 1
        else:
            unresolved_points.append((p, q, b, L0))
        P = [[shift(col) for col in row] for row in P]
    else:
        unresolved_tails.append((p, q, b))
print("Uniform Newton certificates (first L covered, reason):", sorted(tails.items()))
print("Individual smaller L certified:", dict(pointwise))
print("Unresolved individual parameters:", len(unresolved_points), unresolved_points[:30])
print("Unresolved tails (L>=65):", unresolved_tails)
```
