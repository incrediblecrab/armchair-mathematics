```python
from itertools import product
from math import comb, gcd
from collections import Counter

def numerators(p, q, b, L):
    d = p + q + b + 2
    # Columns are the constant, u=X-1, and v=Y-1 terms.
    E = []
    for m in range(d + 2):
        s = rsum = jsum = 0
        for j in range(m + 1):
            r = m - j
            w = (1 + L*r + j)**p * (1 + r + L*j)**q * (1 + j)**b
            s += w
            rsum += r*w
            jsum += j*w
        E.append(((1 + m)*s, rsum, jsum))
    K = [(-1)**k * comb(d + 1, k) for k in range(d + 2)]
    H = [tuple(sum(K[k]*E[i-k][c] for k in range(i + 1))
               for c in range(3)) for i in range(d + 2)]
    assert H.pop() == (0, 0, 0)
    return H

def value(row, u, v):
    c, a, b = row
    return c + a*u + b*v

def witness(root, inequality):
    # Solve root=0, u,v>=0, inequality>=0 over the integers.
    c, a, b = root
    f, g, h = inequality
    if a == b == 0:
        if c:
            return None
        if f >= 0:
            return (0, 0)
        if g > 0:
            return ((-f + g - 1)//g, 0)
        if h > 0:
            return (0, (-f + h - 1)//h)
        return None
    s = gcd(a, b)
    if c % s:
        return None
    if b:
        mod = abs(b)//s
        u = ((-c//s) * pow(a//s, -1, mod)) % mod if mod > 1 else 0
        v = (-c - a*u)//b
        du, dv = b//s, -a//s
    else:
        u, v = -c//a, 0
        du, dv = 0, 1
    lo = hi = None
    for z, step in ((u, du), (v, dv), (f + g*u + h*v, g*du + h*dv)):
        if step > 0:
            bound = -(z//step)
            lo = bound if lo is None else max(lo, bound)
        elif step < 0:
            bound = (-z)//step
            hi = bound if hi is None else min(hi, bound)
        elif z < 0:
            return None
    if lo is not None and hi is not None and lo > hi:
        return None
    k = lo if lo is not None else hi if hi is not None else 0
    ans = u + k*du, v + k*dv
    assert min(ans) >= 0 and value(root, *ans) == 0 and value(inequality, *ans) >= 0
    return ans

stats = Counter()
by_b_L = {}
representatives = {}
first_hit = None
for p, q, b, L in product((4, 8, 12, 16, 20), (4, 8, 12, 16, 20),
                          (0, 2, 6), (2, 16, 256)):
    H = numerators(p, q, b, L)
    root = tuple(sum((-1)**i * row[c] for i, row in enumerate(H)) for c in range(3))
    c, a, z = root
    P = []
    prev = (0, 0, 0)
    for row in H:
        prev = tuple(x-y for x, y in zip(row, prev))
        P.append(prev)
    # Backward alternating sums agree with P when the root equation holds.
    S = [(0, 0, 0)] * len(H)
    for i in range(len(H)-2, -1, -1):
        S[i] = tuple(x-y for x, y in zip(H[i+1], S[i+1]))
    simple = all(min(x) >= 0 or min(y) >= 0 for x, y in zip(P, S))
    stats["prefix_or_suffix_proves_nonnegativity"] += int(simple)
    root_pt = witness(root, (0, 0, 0))
    real_root = c == 0 or min(c*a, c*z) < 0
    if not real_root:
        status = "no_nonnegative_real_root"
    elif root_pt is None:
        s = gcd(a, z)
        status = "gcd_obstruction" if s and c % s else "no_nonnegative_integer_on_line"
    else:
        status = "integer_root_all_quotients_nonnegative"
        for i, (f, g, h) in enumerate(P[:-1]):
            pt = witness(root, (-1-f, -g, -h))
            if pt is None:
                continue
            status = "counterexample"
            if first_hit is None:
                u, v = pt
                coeff = [value(row, u, v) for row in H]
                quot = [value(row, u, v) for row in P[:-1]]
                assert coeff == [x+y for x, y in zip(quot+[0], [0]+quot)]
                first_hit = (p, q, b, L, u+1, v+1, i, quot[i], coeff, quot)
            break
    if status == "counterexample":
        assert not simple
    stats[status] += 1
    by_b_L.setdefault((b, L), Counter())[status] += 1
    if status not in representatives:
        representatives[status] = ((p, q, b, L), root, root_pt)

print("TOTAL BASE PATTERNS:", sum(sum(v.values()) for v in by_b_L.values()))
print("TOTALS:", dict(stats))
for key, counts in sorted(by_b_L.items()):
    print("(b,L)", key, dict(counts))
print("REPRESENTATIVES: ((p,q,b,L), root coefficients in 1,u,v, root witness in u,v)")
for key, example in representatives.items():
    print(key, example)
print("FIRST HIT (p,q,b,L,X,Y,i,quotient_i,h*,quotient):", first_hit)
```
