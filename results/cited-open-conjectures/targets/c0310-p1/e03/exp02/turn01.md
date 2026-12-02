```python
from math import factorial, lcm, prod

base = (0, 5, 12, 24, 31, 45, 56)
B = [tuple(b + d for d in (0, 2, 4)) for b in base]
m = [max(group) for group in B]
D = sum(range(7)) + sum(m)
assert D == 222
den = {j: (j + 4)**(j + 3) for group in B for j in group}
L = [lcm(*(den[j] for j in group)) for group in B]
terms = [[(j, (m[v] - j)//2, L[v]//den[j]) for j in group]
         for v, group in enumerate(B)]

def det(A):
    A = [row[:] for row in A]
    sign = prev = 1
    for k in range(len(A) - 1):
        if not A[k][k]:
            s = next((s for s in range(k + 1, len(A)) if A[s][k]), None)
            if s is None:
                return 0
            A[k], A[s] = A[s], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, len(A)):
            for j in range(k + 1, len(A)):
                A[i][j], rem = divmod(pivot*A[i][j] - A[i][k]*A[k][j], prev)
                assert rem == 0
        prev = pivot
    return sign*A[-1][-1]

def pooled_at(q):
    f = [prod(n + 1 - h + h*q for h in range(1, n + 1))
         for n in range(max(m) + 7)]
    return det([[sum(w*q**shift*f[i+j] for j, shift, w in col)
                 for col in terms] for i in range(7)])

diff = [pooled_at(q) for q in range(D + 1)]
newton = []
for k in range(D + 1):
    c, rem = divmod(diff[0], factorial(k))
    assert rem == 0
    newton.append(c)
    diff = [y - x for x, y in zip(diff, diff[1:])]

p = [newton[-1]]
for k in reversed(range(D)):
    p = ([newton[k] - k*p[0]]
         + [p[i-1] - k*p[i] for i in range(1, len(p))]
         + [p[-1]])
assert p == p[::-1]
assert sum(p) == pooled_at(1)
assert sum(c*(-2)**k for k, c in enumerate(p)) == pooled_at(-2)

C = [p[111-t] for t in range(25)]
print("Column multipliers: L_v = lcm((j+4)^(j+3) for j in B_v)")
print("positive, zero, negative:", sum(x > 0 for x in C),
      C.count(0), sum(x < 0 for x in C))
print("negative offsets:", [t for t, x in enumerate(C) if x < 0])
print("strict decreases away from midpoint:", sum(x > y for x, y in zip(C, C[1:])), "/ 24")
print("cleared coefficient t=0:", C[0])
print("cleared coefficient t=24:", C[24])
print("all 25 cleared coefficients mod 1000000007:", [x % 1000000007 for x in C])
```
