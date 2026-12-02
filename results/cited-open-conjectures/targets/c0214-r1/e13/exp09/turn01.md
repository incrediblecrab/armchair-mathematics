```python
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial

mu = (14, 13, 12, 11, 10, 9, 8)
cases = [(n, s) for n in range(13) for s in (2, 3, 4)]
seed = (0, 1)

def shape(n, s):
    return (23+n, 20+n, 19, 15, 14, 13, 8+s, 7+s, 7, 3, 2, 1)

shapes = {k: shape(*k) for k in [seed] + cases}
area = {k: sum(lam) - sum(mu) for k, lam in shapes.items()}
assert all(m == 57 + 2*(n+s-1) for (n, s), m in area.items())

def pf(a):
    sign, prev = 1, 1
    N = len(a)
    for k in range(0, N-2, 2):
        j = next((j for j in range(k+1, N) if a[k][j]), None)
        if j is None:
            return 0
        if j != k+1:
            a[k+1], a[j] = a[j], a[k+1]
            for row in a:
                row[k+1], row[j] = row[j], row[k+1]
            sign = -sign
        p = a[k][k+1]
        for i in range(k+2, N):
            for j in range(i+1, N):
                x = p*a[i][j] - a[k][i]*a[k+1][j] + a[k][j]*a[k+1][i]
                q, rem = divmod(x, prev)
                assert rem == 0
                a[i][j], a[j][i] = q, -q
        prev = p
    return sign*a[-2][-1]

def paths(dx, dy):
    return comb(dx+dy, dx) if min(dx, dy) >= 0 else 0

def counter(t):
    # Cell (i,j) is an east step from x=j-i at height i+entry.
    # The seven upper paths start at (mu_i,i). For a diagonal cell
    # in the lower half, fix its height h and start AFTER its east step,
    # at (1,h). All sinks are (lambda_i,t-1+i).
    @cache
    def free(i, length):
        return tuple(paths(length-1, t-1+i-h) for h in range(8, t+12))

    @cache
    def fixed(i, length):
        return tuple(paths(length-b, t-1+i-j) for j, b in enumerate(mu, 1))

    @cache
    def pair(i, a, j, b):
        p = q = total = 0
        for x, y in zip(free(i, a), free(j, b)):
            total += p*y - q*x
            p += x
            q += y
        return total

    def count(lam):
        # Within each half, vertex-disjointness enforces its column
        # inequalities. Across the cut it enforces exactly u <= v.
        # LGV and Pfaffian minor summation sum the pinned products
        # without listing O(t^s) tuples. Index 12 is a dummy last free
        # sink/source, making the five selected free starts into six.
        a = [[0]*20 for _ in range(20)]
        for i, x in enumerate(lam):
            for j in range(i+1, 12):
                a[i][j] = pair(i+1, x, j+1, lam[j])
            a[i][12] = sum(free(i+1, x))
            a[i][13:] = fixed(i+1, x)
        for i in range(20):
            for j in range(i+1, 20):
                a[j][i] = -a[i][j]
        return -pf(a)  # (-1)^binom(7,2) from the seven fixed sources
    return count

@cache
def rows(length, t):
    return tuple(combinations_with_replacement(range(t), length))

def directly_pinned(lam, t):
    starts = [i+b for i, b in enumerate(mu+(0,)*5, 1)]
    lengths = [x-b for x, b in zip(lam, mu+(0,)*5)]
    def step(dp, old, new):
        left = max(starts[old], starts[new])
        right = min(starts[old]+lengths[old], starts[new]+lengths[new])
        a, b = left-starts[old], left-starts[new]
        w = right-left
        grouped = {}
        for r, count in dp.items():
            key = r[a:a+w]
            grouped[key] = grouped.get(key, 0) + count
        out = {}
        for r in rows(lengths[new], t):
            key = r[b:b+w]
            if key not in out:
                out[key] = sum(count for z, count in grouped.items()
                               if (all(x <= y for x, y in zip(z, key)) if old < new
                                   else all(x >= y for x, y in zip(z, key))))
        return {r: out[r[b:b+w]] for r in rows(lengths[new], t)}
    upper = {r: 1 for r in rows(lengths[0], t)}
    for i in range(1, 7):
        upper = step(upper, i-1, i)
    lower = {r: 1 for r in rows(lengths[11], t)}
    for i in range(10, 6, -1):
        lower = step(lower, i+1, i)
    s = lengths[6]
    assert starts[6] == 15 and starts[7]+lengths[7] == 15+s
    B = {}
    for r, count in lower.items():
        v = r[-s:]
        B[v] = B.get(v, 0) + count
    return sum(a*b for u, a in upper.items() for v, b in B.items()
               if all(x <= y for x, y in zip(u, v)))

omega = {k: [0] for k in shapes}
for t in range(1, max(area.values())+2):
    count = counter(t)
    for k, lam in shapes.items():
        if t <= area[k]+1:
            val = count(lam)
            if t == 1:
                assert val == 1
            if t in (2, 3):
                direct = directly_pinned(lam, t)
                assert val == direct, (k, t, val, direct)
            omega[k].append(val)

linear = {}
positive_degrees = 0
for k, vals in omega.items():
    m = area[k]
    ell = sum(Fraction((-1)**(j-1)*comb(m, j)*vals[j], j)
              for j in range(1, m+1))
    linear[k] = ell
    d, strict = vals[:], []
    while d:
        strict.append(d[0])
        d = [v-u for u, v in zip(d, d[1:])]
    assert strict.pop() == 0 and all(c > 0 for c in strict[1:])
    assert ell == sum(Fraction((-1)**(j-1)*strict[j], j) for j in range(1, m+1))
    # Integer monomial coefficients of m! Omega(t).
    f, coeff, scale = [1], [0]*(m+1), factorial(m)
    for j in range(1, m+1):
        f = [x-(j-1)*y for x, y in zip([0]+f, f+[0])]
        scale //= j
        for i, x in enumerate(f):
            coeff[i] += strict[j]*scale*x
    assert Fraction(coeff[1], factorial(m)) == ell
    if k != seed:
        positive_degrees += sum(x > 0 for x in coeff[1:])
        bad = [(i, str(Fraction(x, factorial(m)))) for i, x in enumerate(coeff) if x < 0]
        if bad:
            print("CANDIDATE", k, shapes[k], mu, bad, "strict chains", strict, flush=True)

assert linear[seed] == Fraction(1, 14486550)
print("n | ell(s=2) | ell(s=3) | ell(s=4)")
for n in range(13):
    print(n, *(str(linear[n, s]) for s in (2, 3, 4)), sep=" | ")
print("positive nonconstant coefficients", positive_degrees, "of", sum(area[k] for k in cases))
k = min(cases, key=linear.get)
print("minimum (n,s), ell, Omega(2), Omega(3):", k, linear[k], *omega[k][2:4])
for s in (2, 3):
    changes = [linear[n-1, s+1] - linear[n, s] for n in range(1, 13)]
    print("fixed-area widening", s, "->", s+1, "decreases/ties/increases",
          *(sum((x > 0)-(x < 0) == sign for x in changes) for sign in (-1, 0, 1)))
```
