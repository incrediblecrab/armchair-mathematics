```python
from functools import cache
from fractions import Fraction
from math import factorial, prod

def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for a in range(min(n, n if cap is None else cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

@cache
def hooks(mu):
    return prod(a-c + sum(b > c for b in mu[i+1:])
                for i, a in enumerate(mu) for c in range(a))

def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[i+j] += u*v
    return out

def stable_row(J):
    # Coefficients in t=n-2J, ascending; common scale (J!)^2.
    row = []
    for j in range(J+1):
        a = [0] * (2*j+1)
        for mu in partitions(j):
            p = [factorial(J) // hooks(mu)]
            shifts = list(range(j-len(mu))) + [
                j-i+b for i, b in enumerate(mu, 1)]
            for s in shifts:
                p = mul(p, [2*J-s, 1])
            for i, v in enumerate(mul(p, p)):
                a[i] += v
        row.append(a)
    return row

def poly_L(row):
    out = []
    for j in range(len(row)-1):
        p = mul(row[j], row[j])
        if j:
            for i, v in enumerate(mul(row[j-1], row[j+1])):
                p[i] -= v
        out.append(p)
    return out

# Independently compute whole rows at and below the stable thresholds,
# using the tableau corner recurrence rather than the stable hook polynomial.
@cache
def tableaux(mu):
    if not mu:
        return 1
    return sum(tableaux(mu[:i] + ((a-1,) if a > 1 else ()) + mu[i+1:])
               for i, a in enumerate(mu) if i+1 == len(mu) or a > mu[i+1])

rows = {}
for n in range(2, 29):
    a = [0]*(n+2)
    for mu in partitions(n):
        a[mu[0]] += tableaux(mu)**2
    assert sum(a) == factorial(n)
    for r in range(1, 5):
        a = [0] + [a[k]**2-a[k-1]*a[k+1] for k in range(1, n+1)] + [0]
        rows[n, r] = a

stats = {r: [0, 0, 0, 0] for r in range(1, 5)}
mixed, failures = [], []
for J in range(2, 15):
    row = stable_row(J)
    for r in range(1, min(4, J-1)+1):
        row = poly_L(row)
        d, M = J-r, 2*J
        if d > 10:
            continue
        q = row[d]
        scale = factorial(J)**(2**(r+1))
        assert len(q)-1 == 2**(r+1)*d and q[-1] > 0
        assert q[0] == scale*rows[M, r][M-d]
        s = stats[r]
        s[0] += 1
        s[1] += len(q)
        s[2] += sum(c > 0 for c in q)
        if min(q) <= 0:
            mixed.append((d, r, [i for i,c in enumerate(q) if c <= 0]))
        if (d, r) == (1, 1):
            print("Q(4+t), ascending:", [str(Fraction(c, scale)) for c in q])
        for n in range(d+1, M):
            s[3] += 1
            v = rows[n, r][n-d]
            if v <= 0:
                failures.append((n, n-d, r, v))

print("r: (families, shifted coefficients, strictly positive coefficients, pre-stable integer cases)")
for r, s in stats.items():
    print(r, tuple(s))
print("Families with any nonpositive shifted coefficients:", mixed)
print("Nonpositive pre-stable entries (n,k,r,value):", failures)
```
