```python
from collections import Counter
from math import comb, factorial, lcm

def parts(n, lo=1):
    if n == 0:
        yield ()
    for j in range(lo, n + 1):
        for rest in parts(n - j, j):
            yield (j,) + rest

def v5(x):
    assert x
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v

q = [0]
for d in range(1, 150):
    q.append(q[-1] + v5(2*d + 1))

# Exact two-point base for the recursion. The coefficient of x^a y^b
# in the genus-g two-point function, multiplied by 24^g g!, is
# sum_h (-3)^h binom(g,h) binom(3g-1-2h,a-h)/(2h+1).
def two_base(g):
    L = lcm(*(2*h+1 for h in range(g+1)))
    N = 3*g-1
    coeff = [0]*(N+1)
    for h in range(g+1):
        c = (-3)**h * comb(g,h) * (L//(2*h+1))
        for j in range(N-2*h+1):
            coeff[j+h] += c*comb(N-2*h,j)
    den = L * 24**g * factorial(g)
    assert coeff == coeff[::-1] and coeff[0]*24**g*factorial(g) == den
    return [v5(den)-v5(x) for x in coeff]

two = two_base(50)
print("two-point base: denominator exponent histogram (2 <= b <= a):",
      sorted(Counter(two[2:75]).items()))
tot = Counter()
for r in range(31):
    row = Counter()
    for lam in parts(r):
        small = tuple(j+1 for j in lam)
        gt2 = sum(d>2 for d in small)
        gt4 = sum(d>4 for d in small)
        s0 = sum(q[d] for d in small)
        for b in range(max((2,) + small), (149-r)//2+1):
            a = 149-r-b
            row["all"] += 1
            if gt2 + (b>2) + (a>2) < 4 or gt4 + (b>4) + (a>4) < 2:
                row["prior"] += 1
                continue
            row["new"] += 1
            s = s0 + q[b] + q[a]
            if s <= 25:
                row["dyadic_zero"] += 1
            else:
                row["needs_recursion"] += 1
                row["max_precision"] = max(row["max_precision"], s-25)
    for key in ("all","prior","new","dyadic_zero","needs_recursion"):
        tot[key] += row[key]
    print(r, *(row[k] for k in ("all","prior","new","dyadic_zero","needs_recursion","max_precision")))
print("columns: r, all, prior, new, dyadic_zero, needs_recursion, max_precision")
print("total:", dict(tot))
```
