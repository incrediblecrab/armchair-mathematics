```python
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

@cache
def f(n):
    c = [1]
    for h in range(1, n + 1):
        c = [(n + 1 - h)*x + h*y for x, y in zip(c + [0], [0] + c)]
    return tuple(c)

def add_product(dst, a, b, sign):
    for i, x in enumerate(a):
        x *= sign
        for j, y in enumerate(b):
            dst[i + j] += x*y

def integer_det(a):
    prev = sign = 1
    for k in range(len(a) - 1):
        p = next((i for i in range(k, len(a)) if a[i][k]), None)
        if p is None:
            return 0
        if p != k:
            a[k], a[p] = a[p], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                q, rem = divmod(pivot*a[i][j] - a[i][k]*a[k][j], prev)
                assert rem == 0
                a[i][j] = q
        prev = pivot
    return sign*a[-1][-1]

@cache
def specialized(n, v):
    # P_{n+1,1}(v-1,v) from the product in (8.1).
    return factorial(n)*comb((n + 1)*v - 1, n)

def scan(r):
    I = tuple(range(r))
    block = I[:-2]

    @cache
    def fixed(rows):
        s = len(rows)
        if not s:
            return (1,)
        out = [0]*(1 + sum(rows) + s*(s-1)//2)
        for u, i in enumerate(rows):
            add_product(out, fixed(rows[:u] + rows[u+1:]), f(i + s-1),
                        (-1)**(u + s-1))
        return tuple(out)

    cof = {(i, j): fixed(tuple(k for k in I if k != i and k != j))
           for i, j in combinations(I, 2)}
    degrees = []
    neg = zero = rising = 0
    smallest = None
    for L in (r, r+4, r+12):
        for gap in (2, 7, 16):
            M = L + gap
            if M < 12:
                continue
            J = block + (L, M)
            D = sum(I) + sum(J)
            c = [0]*(D+1)
            for (i, j), minor in cof.items():
                pair = [0]*(1 + i + j + L + M)
                add_product(pair, f(i+L), f(j+M), 1)
                add_product(pair, f(i+M), f(j+L), -1)
                add_product(c, minor, pair, (-1)**(i+j+1))

            assert c == c[::-1]
            assert c[0] == prod(factorial(j) for j in J)*prod(
                y-x for x, y in combinations(J, 2))
            # D+1 distinct t=(v-1)/v certify the entire degree-D array.
            for v in range(1, D+2):
                value = sum(x*(v-1)**k*v**(D-k) for k, x in enumerate(c))
                assert value == integer_det([[specialized(i+j, v) for j in J]
                                             for i in I])

            if not degrees and r == 4:
                print("sample I,J,D,k,coefficient:", I, J, D, D//2, c[D//2])
            degrees.append(D)
            rising += all(c[k] < c[k+1] for k in range(D//2))
            zero += c.count(0)
            neg += sum(x < 0 for x in c)
            if min(c) < 0:
                k = next(k for k, x in enumerate(c) if x < 0)
                print("COUNTEREXAMPLE I,J,D,k,coefficient:", I, J, D, k, c[k])
            candidate = (min(c), J, c.index(min(c)))
            smallest = candidate if smallest is None else min(smallest, candidate)

    print("r, minors, degree range, coefficients, negative, zero, rising to middle:",
          r, len(degrees), (min(degrees), max(degrees)), sum(degrees)+len(degrees),
          neg, zero, rising)
    print("smallest coefficient, J, k:", smallest)

for r in (4, 6, 8, 10):
    scan(r)
```
