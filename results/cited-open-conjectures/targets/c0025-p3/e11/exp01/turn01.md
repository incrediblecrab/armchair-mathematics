```python
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, groupby
from math import gcd, isqrt, prod

N = 36
qs = (2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32)
dims = [n for n in range(4, N + 1) if any(n % i == 0 for i in range(2, isqrt(n) + 1))]

def partitions(n, cap):
    if not n:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for tail in partitions(n - i, i):
            yield (i,) + tail

# C(lambda) = q^a * product_m product_{j=1}^m (q^j-(-1)^j),
# where m runs through multiplicities of distinct part sizes.
types = [Counter() for _ in range(N + 1)]
for n in range(1, N + 1):
    for p in partitions(n, n):
        ms = tuple(sorted(sum(1 for _ in g) for _, g in groupby(p)))
        a = sum((2*i + 1)*v for i, v in enumerate(p)) - sum(m*(m+1)//2 for m in ms)
        types[n][a, ms, p[-1] != 1] += 1

def log_derivative(f):
    # Coefficients of z f'(z)/f(z), f(0)=1.
    h = [F(0)]
    for k in range(1, len(f)):
        h.append(k*f[k] - sum(h[j]*f[k-j] for j in range(1, k)))
    return h

def phi(e):
    return sum(gcd(j, e) == 1 for j in range(1, e + 1))

rows = []
for q in qs:
    s = q + 1
    ns = [n for n in dims if gcd(n, s) > 1]
    if not ns:
        continue
    M = max(ns)
    prodj = [1] + list(accumulate((q**j - (-1)**j for j in range(1, M+1)), lambda x,y: x*y))
    qp = [q**i for i in range(M*M + 1)]
    U = [qp[k*(k-1)//2]*prodj[k] for k in range(M+1)]
    A, B = [F(1)], [F(1)]
    for k in range(1, M+1):
        all_size = missed_size = 0
        for (a, ms, missed), mult in types[k].items():
            C = qp[a]*prod(prodj[m] for m in ms)
            size, rem = divmod(U[k], C)
            assert rem == 0
            all_size += mult*size
            if missed:
                missed_size += mult*size
        assert all_size == qp[k*(k-1)]
        A.append(F(all_size, U[k]))
        B.append(F(missed_size, U[k]))

    L = [b-a for b,a in zip(log_derivative(B), log_derivative(A))]
    es = [e for e in range(1, s+1) if s % e == 0 and any(n % e == 0 for n in ns)]
    coeff = {}
    for e in es:
        # f[k] is the coefficient of z^(ek) in the order-e character product.
        f = [F(1)]
        for k in range(1, M//e + 1):
            f.append(F(s, e*k)*sum(L[e*j]*f[k-j] for j in range(1, k+1)))
        coeff[e] = list(accumulate(f)) if e == 1 else f

    batch = []
    for n in ns:
        g = gcd(n, s)
        terms = {e: phi(e)*coeff[e][n//e] for e in es if n % e == 0}
        delta = sum(terms.values())
        order = U[n]//(s*g)
        assert 0 < delta < 1 and (delta*order).denominator == 1
        batch.append((delta, n, q, g, terms))
    rows.extend(batch)
    d,n,_,g,_ = min(batch)
    print("q, #actions, minimizing n, gcd, approximate minimum:", q, len(batch), n, g, float(d), flush=True)

d,n,q,g,terms = min(rows)
print("tested:", len(rows), "strict hits:", [(n,q,str(v)) for v,n,q,_,_ in rows if 325*v < 89])
print("minimum (n,q,gcd):", (n,q,g), "exact delta:", d, "gap:", d-F(89,325))
print("ties:", [(i,j) for v,i,j,_,_ in rows if v == d])
print("character contributions at minimum:", {e:str(x) for e,x in terms.items()})
multi = [r for r in rows if len(r[4]) > 2]
dm,nm,qm,gm,_ = min(multi)
print("at least two nontrivial character orders:", len(multi), "minimum at", (nm,qm,gm), "delta approximately", float(dm))
```
