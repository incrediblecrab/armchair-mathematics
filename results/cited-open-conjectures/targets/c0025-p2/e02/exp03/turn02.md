```python
from collections import Counter
from fractions import Fraction as F
from math import factorial, prod

N = 16
fields = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16)
first_run = {
    (6, 2): F(1764737, 3870720),
    (9, 2): F(6794450988656011, 15388284309995520),
    (4, 3): F(9103, 19440),
    (6, 3): F(5830019521, 13541116680),
}

def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for p in partitions(n-i, i):
            yield (i,) + p

parts = [list(partitions(k, k)) for k in range(N+1)]
weyl = [sum(F((-1)**i, factorial(i)) for i in range(k+1)) for k in range(N+1)]
results = {}

for q in fields:
    h = q+1
    A, B, R = [], [], []
    for k in range(N+1):
        a = b = F(0)
        for p in parts[k]:
            ms = Counter(p).values()
            e = sum(min(i,j) for i in p for j in p) - sum(m*(m+1)//2 for m in ms)
            c = q**e * prod(q**j-(-1)**j for m in ms for j in range(1, m+1))
            a += F(1, c)
            if 1 not in p:
                b += F(1, c)
        A.append(a)
        B.append(b)
        if k:
            assert a*q*(1-F(1, (-q)**k)) == A[k-1]
        R.append(b - sum(A[i]*R[k-i] for i in range(1, k+1)))

    # C = A exp(-u/h) is the local cycle series omitting cycles of length one.
    C = [sum(A[k-j]*F((-1)**j, h**j*factorial(j)) for j in range(k+1))
         for k in range(N+1)]
    assert C[:2] == B[:2]
    for k in range(2, N+1):
        regular = F(1, h*q**(k-1))
        assert 0 <= C[k] <= regular <= B[k]

    # GU class mass by (dimension, determinant). Replace the unrestricted
    # local factor A(u z^t) by B(u z^t) for each norm-one eigenvalue t.
    mass = [[F(int(a == 0)) for a in range(h)]] + [[F(1,h)]*h for _ in range(N)]
    for t in range(h):
        old = mass
        mass = [[sum(old[n-k][(a-t*k) % h]*R[k] for k in range(n+1))
                 for a in range(h)] for n in range(N+1)]
    for n in range(2, N+1):
        if (n,q) in ((2,2), (2,3), (3,2)):
            continue
        delta = h*mass[n][0]
        if (n,q) in first_run:
            assert delta == first_run[n,q]
        assert delta >= weyl[n] >= F(1,3) > F(89,325)
        results[n,q] = delta

key = min(results, key=results.get)
print("simple PSU actions:", len(results), "minimum at", key, "delta =", results[key])
print("minimum minus 89/325 =", results[key]-F(89,325))
print("All four class sums reproduced; delta >= !n/n! in every tested action.")
```
