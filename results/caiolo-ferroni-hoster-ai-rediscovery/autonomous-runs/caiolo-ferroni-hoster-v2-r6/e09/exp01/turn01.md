```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import comb, gcd

N = 18
fields = (3, 5, 7, 9, 11)
# Type (d,k,e): ambient subspace dimension d, nonsingular rank k,
# quadratic character e of the determinant of its nonsingular quotient.
bottom = (0, 0, 1)
types = [[(d, k, e) for k in range(d + 1)
          for e in ((1, -1) if k else (1,))] for d in range(N + 1)]

def geometry(q):
    line = [(q**d - 1) // (q - 1) for d in range(N + 1)]
    minus = 1 if q % 4 == 1 else -1
    gaussian = [[1]]
    for d in range(1, N + 1):
        a = gaussian[-1]
        gaussian.append([1] + [a[j-1] + q**j * a[j] for j in range(1, d)] + [1])

    # In order: isotropic, square norm, nonsquare norm projective points.
    def nonsingular_points(k, e):
        if not k:
            return (0, 0, 0)
        m = k // 2
        eps = e * minus**m
        a = q**(k - 1)
        if k % 2:
            return ((a - 1) // (q - 1),
                    (a + eps * q**m) // 2, (a - eps * q**m) // 2)
        b = eps * q**(m - 1)
        return ((a + (q - 1)*b - 1) // (q - 1), (a - b)//2, (a - b)//2)

    points, hyper, lower = {}, {}, {}
    for d, layer in enumerate(types):
        for t in layer:
            _, k, e = t
            h = d - k
            z, s, u = nonsingular_points(k, e)
            points[t] = (line[h] + q**h*z, q**h*s, q**h*u)
            assert sum(points[t]) == line[d]
            hp = {}
            if h:
                hp[(d-1, k, e)] = q**k * line[h]
            if z:
                hp[(d-1, k-2, e*minus)] = z
            if s:
                hp[(d-1, k-1, e)] = s
            if u:
                hp[(d-1, k-1, -e)] = u
            assert sum(hp.values()) == line[d]
            hyper[t] = hp
            rows = [{} for j in range(d)] + [{t: 1}]
            if d:
                rows[d-1] = hp
            for j in range(d-2, -1, -1):
                a = defaultdict(int)
                for v, m in hp.items():
                    for w, c in lower[v][j].items():
                        a[w] += m*c
                # A fixed j-space lies in [d-j]_q intermediate hyperplanes.
                div = line[d-j]
                assert all(c % div == 0 for c in a.values())
                rows[j] = {w: c//div for w, c in a.items()}
            assert [sum(a.values()) for a in rows] == gaussian[d]
            lower[t] = rows
            if d:
                assert tuple(rows[1].get(w, 0) for w in types[1]) == points[t]
    return points, hyper, lower

# U_j is (1+x+...+x^j)/(1+x)^j in the coordinate y=x/(1+x)^2.
U = [tuple((-1)**i * comb(j-i, i) for i in range(j//2 + 1))
     for j in range(N + 1)]

def combine(sums, r, top):
    a = [0] * ((r-int(top))//2 + 1)
    for j in range(r):
        gap = r-j
        sign = 1 if gap % 2 else -1
        for i, c in enumerate(sums[j]):
            if c:
                for k, b in enumerate(U[gap-int(top)]):
                    a[i+k] += sign*c*b
    return tuple(a)

def primitive(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    if not p:
        return ()
    g = gcd(*p)
    return tuple(a//g for a in p)

def variations(s):
    v = [x > 0 for x in s if x]
    return sum(a != b for a, b in zip(v, v[1:]))

@lru_cache(None)
def sturm(p):
    # Positive rescalings only, including when the divisor leads negatively.
    seq = [p]
    b = primitive(i*p[i] for i in range(1, len(p)))
    a = p
    while b:
        seq.append(b)
        while a and len(a) >= len(b):
            shift = len(a) - len(b)
            c, m = a[-1], abs(b[-1])
            s = 1 if b[-1] > 0 else -1
            v = [m*x for x in a]
            for i, x in enumerate(b):
                v[i+shift] -= s*c*x
            a = primitive(v)
        a, b = b, tuple(-x for x in a)
    left = variations(f[-1]*(-1)**(len(f)-1) for f in seq)
    right = variations(f[0] for f in seq)
    gcddeg = len(seq[-1])-1 if len(p) > 1 else 0
    return left, right, len(p)-1-gcddeg

def keep_min(store, key, num, den, param, g):
    old = store.get(key)
    if old is None or num*old[1] < old[0]*den:
        store[key] = (num, den, param, g)

best = {}
counts = Counter()
repeats = Counter()
defects = Counter()
sample = {}
for q in fields:
    points, hyper, lower = geometry(q)
    for mask in range(1, 7):  # bits 1,2,4 = zero, square, nonsquare
        count = {t: sum(a for i, a in enumerate(v) if mask & (1 << i))
                 for t, v in points.items()}
        span = {t for t, hp in hyper.items()
                if not hp or count[t] > max(count[v] for v in hp)}
        L = {bottom: (1,)}
        for d in range(1, N+1):
            for t in types[d]:
                if t not in span:
                    continue
                sums = []
                for j, row in enumerate(lower[t][:d]):
                    a = [0]*(j//2+1)
                    for w, c in row.items():
                        if w in L:
                            for i, b in enumerate(L[w]):
                                a[i] += c*b
                    sums.append(a)
                L[t] = combine(sums, d, False)
                if d < 5 or t[1] != d:
                    continue
                e = t[2]
                for r in range(1, d+1):
                    g = combine(sums, r, True)
                    assert g[0] > 0 and all(c >= 0 for c in g)
                    p = primitive(g)
                    left, right, sqdeg = sturm(p)
                    param = (q, d, e, mask, r)
                    if left-right != sqdeg:
                        print("CANDIDATE (q,n,det_character,mask,trunc_rank)", param,
                              "gamma", g, "Sturm V(-inf),V(0),squarefree degree",
                              (left, right, sqdeg), flush=True)
                        raise SystemExit
                    counts[q] += 1
                    repeats[q] += sqdeg < len(p)-1
                    defects[q] += len(p) < len(g)
                    if r == 5:
                        A, B, C = g
                        keep_min(best, (q, "all rank 5"), B*B, 4*A*C, param, g)
                        if d == 5:
                            keep_min(best, (q, "native rank 5"), B*B, 4*A*C, param, g)
                    D = len(p)-1
                    for i in range(1, D):
                        # Ratio to the Newton bound; at degree 2 it is B^2/(4AC).
                        keep_min(best, "Newton", g[i]**2*i*(D-i),
                                 g[i-1]*g[i+1]*(i+1)*(D-i+1), param+(i,), g)
                    if q == 3 and d == r == 5 and e == 1:
                        sample[mask] = (count[t], tuple(sum(c for w,c in row.items()
                                        if w in span) for row in lower[t]), g)
        assert all((n,n,e) in span for n in range(5,N+1) for e in (1,-1))
    print("q", q, "tested", counts[q], "repeated gamma roots", repeats[q],
          "gamma degree drops", defects[q], flush=True)
    for key in ("native rank 5", "all rank 5"):
        a,b,param,g = best[q,key]
        print(key, "minimum R", Fraction(a,b), "at", param, "gamma", g, flush=True)

print("q=3,n=r=5,det square: mask -> (points,flat counts,gamma)", sample)
a,b,param,g = best["Newton"]
print("minimum Newton ratio:", Fraction(a,b), "at (q,n,e,mask,r,i)", param,
      "gamma", g)
print("TOTAL", sum(counts.values()), "exact Sturm tests; no counterexample")
```
