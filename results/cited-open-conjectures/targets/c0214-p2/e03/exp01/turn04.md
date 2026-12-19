```python
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial

def shapes(p):
    for k in range(p + 1):
        yield from combinations(range(p, 0, -1), k)

# Test whether three or more tail sources can contribute to the linear
# coefficient that is being decomposed into suffixes. Compute their ordered
# determinant sums directly, without a Pfaffian or the reported beta formula.
P = 8
N = P * (P + 1) // 2
scale = factorial(N)
fall = [1]
basis = []
for d in range(N + 1):
    basis.append([x * (scale // factorial(d)) for x in fall])
    fall = [x - d*y for x, y in zip([0] + fall, fall + [0])]

checks = [0] * (P + 1)
base_checks = beta_checks = 0
for a in shapes(P):
    r = len(a)
    if r < 2:
        continue
    size = 1 << r
    cols = [[i for i in range(r) if m >> i & 1] for m in range(size)]
    deg = [sum(a[i] for i in c) for c in cols]
    v = [1] + [0] * (size - 1)
    values = [[n] for n in v]
    for u in range(sum(a) + 1):
        row = [comb(a[i] + i - r + u, a[i] - 1) for i in range(r)]
        # Prepend this source, i.e. Laplace-expand its determinant row.
        v = [v[m] + sum((-1)**k * row[i] * v[m ^ (1 << i)]
                        for k, i in enumerate(c)) for m, c in enumerate(cols)]
        for m in range(1, size):
            if u <= deg[m]:
                values[m].append(v[m])

    for m in range(1, size):
        c = cols[m]
        h = (len(c) + 1) // 2
        n = deg[m]
        low = [0] * max(2, h)
        diff = values[m]
        for d in range(n + 1):
            for k, w in enumerate(basis[d][:len(low)]):
                low[k] += diff[0] * w
            diff = [y-x for x, y in zip(diff, diff[1:])]
        assert diff == [0], (a, c, "degree bound")
        assert not any(low[:h]), (a, c, "unexpected low-degree term", low)
        checks[len(c)] += 1
        p = a[0]
        if c == [0]:
            assert F((-1)**(r+1) * low[1], scale) == F(1, r*comb(p,r))
            base_checks += 1
        if len(c) == 2 and c[0] == 0:
            j = c[1]
            y = a[j]
            got = F((-1)**(j+1) * low[1], scale)
            want = F((p-y-2*j)*factorial(p-j-1)*factorial(y+j-1),
                     factorial(p+y))
            assert got == want, (a, c, got, want)
            beta_checks += 1

print("Ordered determinant sums with vanishing order >= ceil(m/2), by m:",
      list(enumerate(checks))[1:])
print("Signed one- and two-source coefficients checked:", base_checks, beta_checks)

def inside(b, a):
    return len(b) <= len(a) and all(x <= y for x, y in zip(b, a))

def chains(a, b):
    states = sorted((x for x in shapes(a[0]) if inside(b,x) and inside(x,a)),
                    key=sum)
    pred = [[j for j in range(i) if inside(states[j], x)]
            for i, x in enumerate(states)]
    v = [1] + [0] * (len(states)-1)
    c = []
    for d in range(1, sum(a)-sum(b)+1):
        v = [sum(v[j] for j in js) for js in pred]
        c.append(v[-1])
    return c, sum(F((-1)**(d-1)*x,d) for d,x in enumerate(c,1))

a, q = (6,3,2,1), 2
b = a[1:q]
packed = tuple(a[0]-i for i in range(q)) + a[q:]
c, sq = chains(a,b)
_, s1 = chains(a,())
_, bound = chains(packed,())
print("Smallest below-both-endpoints example:", a, b, "chains:", c)
print("S_q, S_1, base, packed outer, packed straight, exact gap:",
      sq, s1, F(1,len(a)*comb(a[0],len(a))), packed, bound, sq-bound)
assert 0 < bound < sq < min(s1, F(1,len(a)*comb(a[0],len(a))))
```
