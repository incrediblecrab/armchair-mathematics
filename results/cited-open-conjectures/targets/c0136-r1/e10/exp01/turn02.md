```python
from collections import Counter
from math import comb, factorial, lcm

def v5(x):
    assert x
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v

def parts(n, lo=1):
    if n == 0:
        yield ()
    for j in range(lo, n + 1):
        for rest in parts(n-j, j):
            yield (j,) + rest

# U[g,n] bounds the denominator exponent of the ENTIRE n-point function.
# In the unnormalized n-point KdV recursion, multiply F[g,n] by
# (2g+n-1)*sum(x); the handle term is sum(x)^4 F[g-1,n]/12,
# and the ordered splits have factor sum(x_I)^2 sum(x_J)^2/2.
# Multiplying by the primitive polynomial sum(x) preserves 5-adic content.
# F[0,1]=x^-2 and F[0,2]=1/(x+y) also have content valuation zero.
N = 32
U = [[0]*(N+1) for _ in range(51)]
for g in range(1,51):
    U[g][1] = v5(factorial(g))
    L = lcm(*(2*h+1 for h in range(g+1)))
    deg = 3*g-1
    # Exact two-point base, using symmetry to compute only half the coefficients.
    c = [0]*(deg//2 + 1)
    for h in range(g+1):
        w = (-3)**h * comb(g,h) * (L//(2*h+1))
        for a in range(h, min(deg-h, deg//2)+1):
            c[a] += w*comb(deg-2*h,a-h)
    U[g][2] = v5(L*factorial(g)) - min(map(v5,c))
    for n in range(3,N+1):
        split = max(U[h][i]+U[g-h][n-i]
                    for i in range(1,n//2+1) for h in range(g+1))
        U[g][n] = v5(2*g+n-1) + max(U[g-1][n],split)

print("genus 50 KdV denominator bounds by number of marks:", U[50][1:])

# A second bound: normalize only the small insertions by (2d+1)!!.
# DVV then has 5-integral join/handle/split coefficients, including joins
# into an unnormalized large mark. String and dilaton do too: lowering a
# normalized mark introduces the integer 2d+1. At terminal vertices there
# are at most two unnormalized marks in the entire recursion tree. Their
# positive-genus terminal factors are exact one- or two-point integrals.
# The exceptional DVV base <tau_1>_1 has 5-unit denominator.
# Thus the terminal denominator cost is bounded by the maximum below.
terminal = max([0] + [U[h][2] for h in range(1,51)]
               + [U[h][1]+U[k][1] for h in range(51) for k in range(51-h)])
q = [0]
for d in range(1,150):
    q.append(q[-1] + v5(2*d+1))
print("two distinguished marks: maximum terminal cost",terminal)

stats = Counter()
by_n = Counter()
by_r = Counter()
shapes = Counter()
for r in range(31):
    for lam in parts(r):
        small = tuple(j+1 for j in lam)
        n = len(small)+2
        # The prior cut forces b>=5 and at least two small marks >2:
        # sorting makes these necessary and sufficient.
        if sum(d>2 for d in small) < 2:
            continue
        lo, hi = max(5, small[-1]), (149-r)//2
        count = max(0,hi-lo+1)
        if not count:
            continue
        stats["new"] += count
        if U[50][n] <= 25:
            stats["KdV certifies zero"] += count
        elif terminal + sum(q[d] for d in small) <= 25:
            stats["partial DVV certifies zero"] += count
        else:
            stats["remaining"] += count
            by_n[n] += count
            by_r[r] += count
            shapes[(r,n)] += 1
assert stats["new"] == 1470732
print(dict(stats))
print("remaining counts by n:",sorted(by_n.items()))
print("remaining counts by r:",sorted(by_r.items()))
print("remaining small partitions:",sum(shapes.values()))
```
