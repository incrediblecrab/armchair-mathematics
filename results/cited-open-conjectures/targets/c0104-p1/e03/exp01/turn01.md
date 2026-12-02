```python
from math import factorial, prod, gcd
from fractions import Fraction
from itertools import combinations

def det(rows):
    a = [row[:] for row in rows]
    scale = 1
    for i, row in enumerate(a):
        g = gcd(*row)
        if g == 0:
            return 0
        if g > 1:
            a[i] = [z // g for z in row]
            scale *= g
    prev = 1
    for k in range(len(a) - 1):
        if not a[k][k]:
            s = next((i for i in range(k + 1, len(a)) if a[i][k]), None)
            if s is None:
                return 0
            a[k], a[s] = a[s], a[k]
            scale = -scale
        row = a[k]
        pivot = row[k]
        for i in range(k + 1, len(a)):
            target = a[i]
            z = target[k]
            for j in range(k + 1, len(a)):
                target[j] = (pivot * target[j] - z * row[j]) // prev
        prev = pivot
    return scale * a[-1][-1]

def terms(r, J, t):
    c, e = [0], [0]
    for n in range(1, r + J[-1]):
        v, w = 1, 0
        for h in range(1, n):
            f = h + (n - h) * t
            v, w = v * f, w * f + v
        c.append(v)
        e.append(w)
    C = [[c[i+j] for j in J[1:]] for i in range(1, r)]
    E = [[e[i+j] for j in J[1:]] for i in range(1, r)]
    trace = sum(det(C[:k] + [E[k]] + C[k+1:]) for k in range(r-1))
    border = [C[i-1] + [c[i]] for i in range(1, r)]
    border.append([c[j] for j in J[1:]] + [0])
    return trace, -det(border)

def interpolate(values):
    diff = list(values)
    newton = []
    fac = 1
    while diff:
        q, rem = divmod(diff[0], fac)
        assert rem == 0
        newton.append(q)
        fac *= len(newton)
        diff = [b - a for a, b in zip(diff, diff[1:])]
    p = [newton[-1]]
    for k in range(len(newton)-2, -1, -1):
        p = ([newton[k] - k*p[0]]
             + [p[j-1] - k*p[j] for j in range(1, len(p))]
             + [p[-1]])
    return p

def eval_poly(p, t):
    v = 0
    for z in reversed(p):
        v = v*t + z
    return v

def original_layer_at(r, J, t):
    # Divide each positive-index row of the original minor by x.
    # Only the constant and linear terms of the resulting determinant are needed.
    first, second = [0], [0]
    for n in range(1, r + J[-1]):
        factors = [h + (n-h)*t for h in range(1, n)]
        v = prod(factors)
        first.append(v)
        second.append(sum(v//f for f in factors))
    partial = {0: (1, 0)}
    for i in range(r):
        nxt = {}
        for mask, (s0, s1) in partial.items():
            for k, j in enumerate(J):
                bit = 1 << k
                if mask & bit:
                    continue
                if i == 0:
                    a0, a1 = int(j == 0), first[j]
                else:
                    a0, a1 = first[i+j], second[i+j]
                sign = -1 if (mask >> (k+1)).bit_count() % 2 else 1
                u, v = nxt.get(mask | bit, (0, 0))
                nxt[mask | bit] = (u + sign*s0*a0, v + sign*(s0*a1+s1*a0))
        partial = nxt
    return partial[(1 << r)-1][1]

for r in (8, 10):
    for m in (8, 20, 32):
        J = [0, *range(m+1, m+r)]
        d = sum(range(r)) + sum(J) - r
        av, bv = zip(*(terms(r, J, t) for t in range(d+1)))
        A, B = interpolate(av), interpolate(bv)
        F = [a-b for a, b in zip(A, B)]
        assert A == A[::-1] and B == B[::-1]
        delta = prod(v-u for u, v in combinations(J, 2))
        endpoint = delta * prod(factorial(j-1) for j in J[1:]) * sum(
            Fraction(1, h) for j in J[1:] for h in range(1, j))
        assert F[0] == endpoint
        assert eval_poly(F, d+1) == original_layer_at(r, J, d+1)
        neg = [p for p, f in enumerate(F) if f < 0]
        print("r,m,d", (r,m,d), "net (+,0,-)",
              (sum(f > 0 for f in F), F.count(0), len(neg)),
              "strictly increases to midpoint", all(F[p-1] < F[p] for p in range(1, d//2+1)),
              "trace/rank all positive", (min(A)>0, min(B)>0), flush=True)
        if min(A) > 0:
            p = max(range(d//2+1), key=lambda k: Fraction(B[k], A[k]))
            ratio = Fraction(B[p], A[p])
            print("max rank/trace: first p", p, "floor(10^6 * ratio)", 10**6*ratio//1,
                  "exact ratio if short", str(ratio) if len(str(ratio)) <= 80 else "(long)", flush=True)
        if (r,m) == (8,8):
            print("sample p=1, net coefficient", F[1], flush=True)
        if neg:
            p = neg[0]
            print("candidate I,J,(x,a,b) exponents,value", list(range(r)), J,
                  (r,d-p,p), F[p], flush=True)
            direct = interpolate([original_layer_at(r, J, t) for t in range(d+1)])
            assert direct == F
            print("independently recomputed negative coefficient", direct[p], flush=True)
```
