```python
from collections import defaultdict
from functools import cache
from math import factorial, isqrt

# Integer polynomials in p, coefficients in ascending order.
def mul(u, v):
    w = [0] * (len(u) + len(v) - 1)
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            w[i+j] += x*y
    return w

@cache
def Q(n, k):
    if k == 0 or k == n:
        return [1]
    u = Q(n-1, k-1)
    v = [0]*k + Q(n-1, k)
    return [(u[i] if i < len(u) else 0) + (v[i] if i < len(v) else 0)
            for i in range(max(len(u), len(v)))]

# Convert opposite-lattice flag counts directly to gamma coefficients:
# reverse the omitted ranks, then expand each flag h-number by inclusion-exclusion.
weight = [[0]*64 for _ in range(4)]
for s in range(64):
    if s & 1 or s & (s << 1):
        continue
    D = 63 ^ s
    T = D
    while True:
        weight[s.bit_count()][T] += (-1)**((D ^ T).bit_count())
        if T == 0:
            break
        T = (T-1) & D

# b[i][h] = [m^h] 720*(-1)^i*binom(m,i).
b = []
falling = [1]
for i in range(7):
    b.append([(-1)**i * (720//factorial(i)) * x for x in falling])
    falling = mul(falling, [-i, 1])

# g[k][d,h] = [p^d a^h] 720*gamma_k after m = a*p.
g = [defaultdict(int) for _ in range(4)]
for T in range(64):
    ranks = [j for j in range(1, 7) if T & (1 << (j-1))]
    j = max(ranks, default=0)
    flag = [1]
    for lo, hi in zip(ranks, ranks[1:]):
        flag = mul(flag, Q(hi, lo))
    for i in range(j+1):
        v = mul(flag, Q(7-i, j-i))
        for k in range(4):
            w = weight[k][T]
            if not w:
                continue
            for d, x in enumerate(v):
                for h, y in enumerate(b[i]):
                    g[k][d+h, h] += w*x*y
g = [{key: x for key, x in row.items() if x} for row in g]

c720 = [(-1)**i*(720//factorial(i)) for i in range(7)]
for k, (alpha, beta) in enumerate([(1,0), (4,1), (3,3), (0,1)]):
    assert max(d for d,h in g[k]) == 21-k
    assert [g[k].get((21-k,h), 0) for h in range(7)] == [
        alpha*x + (720*beta if h == 0 else 0) for h,x in enumerate(c720)]

def horner(row, x):
    y = 0
    for v in reversed(row):
        y = y*x + v
    return y

def cutoff(label, terms, degree, margin):
    poly = defaultdict(int)
    for row, shift, factor in terms:
        for (d,h), x in row.items():
            poly[d+shift,h] += factor*x
    B = [0]*degree
    for (d,h), x in poly.items():
        if x and d != degree:
            assert d < degree
            B[d] += abs(x)
    q = 11
    while horner(B,q) >= margin*q**degree:
        q += 1
    # Rounded upward, in thousandths of the leading sign margin.
    den = margin*q**degree
    ceiling = (1000*horner(B,q) + den-1)//den
    print(label, "cutoff", q, "error/margin <=", str(ceiling)+"/1000")
    return q

C = max(
    cutoff("G(0)", [(g[0],0,1)], 21, 265),
    cutoff("gamma_3", [(g[3],0,1)], 18, 720),
    cutoff("G(-p)", [(g[k],k,(-1)**k) for k in range(4)], 21, 720),
    cutoff("27G(-p/3)", [(g[k],k,(-1)**k*3**(3-k)) for k in range(4)], 21, 720)
)

def rows_at(p):
    rows = [[0]*7 for _ in range(4)]
    for k in range(4):
        for (d,h), x in g[k].items():
            rows[k][h] += x*p**(d-h)
    return rows

def gamma(rows, m):
    vals = [horner(row,m) for row in rows]
    assert all(x % 720 == 0 for x in vals)
    return tuple(x//720 for x in vals)

def disc(u,v,w,t):
    return v*v*w*w - 4*t*v**3 - 4*u*w**3 - 27*u*u*t*t + 18*u*v*w*t

print("sample (11,7), gamma ascending:", gamma(rows_at(11),7))
primes = [p for p in range(11,C) if all(p%d for d in range(2,isqrt(p)+1))]
pairs = badcoeff = negative = zero = fail1 = fail3 = 0
minimum = witness = None
for p in primes:
    rows = rows_at(p)
    for m in range(7,p):
        u,v,w,t = gamma(rows,m)
        D = disc(u,v,w,t)
        pairs += 1
        badcoeff += min(u,v,w,t) <= 0
        negative += D < 0
        zero += D == 0
        fail1 += u-p*v+p*p*w-p**3*t <= 0
        fail3 += 27*u-9*p*v+3*p*p*w-p**3*t >= 0
        if minimum is None or D < minimum[0]:
            minimum = D,p,m
        if D < 0 and witness is None:
            witness = p,m,(u,v,w,t),D
print("uniform cutoff:", C, "finite primes:", primes, "pairs:", pairs)
print("nonpositive coefficient / negative discriminant / zero discriminant:", badcoeff,negative,zero)
print("finite separator failure counts:", fail1,fail3)
print("minimum finite (discriminant,p,m):", minimum)
print("counterexample:", witness)
```
