```python
from functools import cache
from math import factorial, prod
from sympy import Poly, Rational, Symbol, ZZ, ceiling, floor

def partitions(j, cap):
    if j == 0:
        yield ()
    else:
        for a in range(min(j, cap), 0, -1):
            for tail in partitions(j - a, a):
                yield (a,) + tail

def hook_product(mu):
    return prod(mu[i] - col + sum(v >= col for v in mu[i+1:]) + 1
                for i in range(len(mu)) for col in range(1, mu[i] + 1))

tails = [[(mu, hook_product(mu)) for mu in partitions(j, j)]
         for j in range(17)]

@cache
def A(s, j):
    width = s - j
    if width < 1:
        return 0
    total = 0
    for mu, hooks in tails[j]:
        if mu and mu[0] > width:
            continue
        num = (prod(s - i for i in range(j - len(mu))) *
               prod(width - v + i for i, v in enumerate(mu, 1)))
        f, rem = divmod(num, hooks)
        assert rem == 0
        total += f*f
    return total

@cache
def products(d, m, n):
    return (sum(A(m-1, j)*A(n+1, d-j) for j in range(d+1)),
            sum(A(m, j)*A(n, d-j) for j in range(d+1)))

def F(d, m, n):
    a, b = products(d, m, n)
    return a - b

for s in range(1, 18):
    assert sum(A(s, j) for j in range(s)) == factorial(s)
assert products(4, 5, 5) == (5938, 5035)

# Convert the Newton interpolant at N to an integer polynomial in z=n-N,
# scaled by k!, where k=2d-1. Coefficients here are in ascending order.
def scaled_poly(c, z):
    k = len(c) - 1
    coeff = [0]*(k+1)
    falling = [1]
    for r, v in enumerate(c):
        scale = v * (factorial(k)//factorial(r))
        for i, w in enumerate(falling):
            coeff[i] += scale*w
        falling = [a-r*b for a, b in zip([0]+falling, falling+[0])]
    return Poly.from_list(coeff[::-1], gens=z, domain=ZZ).primitive()[1]

z = Symbol("z")
pairs = direct = root_count = entries = max_shift = 0
negative, zeros = set(), set()
min_step = None
print("d | minimum (F,m,n,t,left,right) | real roots at n>=N | max Newton shift")
for d in range(2, 17):
    k = 2*d - 1
    best, roots_d, shift_d = None, 0, 0
    for m in range(d, 2*d+2):
        N = max(m, 2*d)
        pairs += 1
        direct += N-m
        row = [F(d, m, N+i) for i in range(k+2)]
        c = []
        while row:
            c.append(row[0])
            row = [b-a for a, b in zip(row, row[1:])]
        assert c.pop() == 0 and c[-1] == factorial(2*d)//factorial(d)

        # Isolate all relevant real roots exactly. Probe the boundary and
        # integers on either side of each isolating interval (width <= 1/2).
        roots = scaled_poly(c, z).intervals(inf=0, eps=Rational(1, 2))
        probes = {N}
        for (lo, hi), mult in roots:
            roots_d += 1
            probes.update(N+i for i in range(max(0, int(floor(lo))-1),
                                               int(ceiling(hi))+2))
        for n in probes:
            if F(d, m, n) < 0:
                negative.add((d, m, n, m+n-d, *products(d, m, n)))

        # A second exact certificate also locates the global integer minimum:
        # nonnegative Newton coefficients imply the tail is nondecreasing.
        B = N
        while min(c) < 0:
            c = [a+b for a, b in zip(c, c[1:])] + [c[-1]]
            B += 1
        entries += len(c)
        shift_d = max(shift_d, B-N)
        for n in range(m, B+1):
            left, right = products(d, m, n)
            val = left-right
            item = (val, m, n, m+n-d, left, right)
            best = item if best is None else min(best, item)
            if val < 0:
                negative.add((d, m, n, m+n-d, left, right))
            if val == 0:
                zeros.add((d, m, n, m+n-d))
            # On n>=B the forward difference is itself nondecreasing.
            step = (F(d, m, n+1)-val, d, m, n)
            min_step = step if min_step is None else min(min_step, step)
    root_count += roots_d
    max_shift = max(max_shift, shift_d)
    print(d, best, roots_d, shift_d, sep=" | ")
print("pairs, direct values below N, Newton entries, relevant roots, max shift:",
      pairs, direct, entries, root_count, max_shift)
print("minimum forward step (value,d,m,n):", min_step)
print("zeros through Newton anchors (d,m,n,t):", sorted(zeros))
print("negative witnesses (d,m,n,t,left,right):", sorted(negative))
```
