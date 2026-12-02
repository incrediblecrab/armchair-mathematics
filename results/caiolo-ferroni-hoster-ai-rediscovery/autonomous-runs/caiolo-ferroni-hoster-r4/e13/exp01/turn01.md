```python
from math import comb
from collections import Counter
import sympy as sp

t = sp.symbols("t")
P = lambda c: sp.Poly(c, t, domain=sp.ZZ)
zero, one, T = P(0), P(1), P(t)
K = 31

# p_j = (1+x+...+x^j)/(1+x)^j in the coordinate t=x/(1+x)^2.
p = [one, one]
for j in range(2, K+1):
    p.append(p[-1] - T*p[-2])

# Proposition 4.6: normalized dual augmented polynomial of a Boolean interval.
aug = [one]
for m in range(1, K+1):
    aug.append(sum(((-1)**(m-j+1)*comb(m,j)*p[m-j]*aug[j]
                    for j in range(m)), zero))

# Independent permutation computation. F[f] counts permutations starting at
# f+1 with stable descents; N[f] additionally forbids an initial descent.
F, N = [one], [one]
refined = {1: F}
for m in range(2, K+1):
    suffix, prefix = sum(F, zero), zero
    FF, NN = [], []
    for f in range(m):
        NN.append(suffix)
        FF.append(suffix + T*prefix)
        if f < m-1:
            suffix -= F[f]
            prefix += N[f]
    F, N = FF, NN
    refined[m] = F

def direct_flags(k, s):
    # Boolean subset chains on s labels at ranks contained in [k-1].
    size = 1 << (k-1)
    beta = []
    for mask in range(size):
        prev, count = 0, 1
        for j in range(1, k):
            if mask & (1 << (j-1)):
                count *= comb(s-prev, j-prev)
                prev = j
        beta.append(count)
    for i in range(k-1):
        for mask in range(size):
            if mask & (1 << i):
                beta[mask] -= beta[mask ^ (1 << i)]
    return P(sum(beta[(size-1)^S]*t**S.bit_count()
                 for S in range(size) if not S & (S << 1)))

def small_rational(a, b):
    mid, bound = (a+b)/2, 1
    while True:
        q = mid.limit_denominator(bound)
        if a < q < b:
            return q
        bound *= 2

total = 0
for k in range(7, K+1):
    d = k//2
    # B_s is the augmented gamma polynomial for U_{k,s}.
    b = [(-1)**(k-j+1)*p[k-j]*aug[j] for j in range(k)]
    if k <= 8:
        for s in (k, k+1, k+4):
            assert direct_flags(k,s) == sum((comb(s,j)*b[j] for j in range(k)), zero)

    Q = [sum(((k-j)*comb(k+1,j-i)*b[j] for j in range(i,k)), zero)
         for i in range(k)]
    for i in range(k):
        alt = sum(((l+1)*comb(k-1-l,i)*refined[k][l]
                   for l in range(k-i)), zero)
        assert Q[i] == alt, (k,i,"refined identity")

    intervals = []
    for i, q in enumerate(Q):
        roots = q.intervals(eps=sp.Rational(1, 2**52), fast=True)
        assert len(roots) == q.degree() and all(m == 1 and hi < 0
                 for (lo,hi),m in roots), (k,i,"not distinct negative",roots)
        # Ascending positive magnitudes of the negative roots.
        intervals.append([(-hi,-lo) for (lo,hi),m in reversed(roots)])
    assert all(len(row) in (d-1,d) for row in intervals)
    nodes = []
    for j in range(1,d):
        a = max(row[j-1][1] for row in intervals)
        bnd = min(row[j][0] for row in intervals if len(row)>j)
        if not a < bnd:
            print("UNRESOLVED GAP", k+1,j,a,bnd,flush=True)
            break
        nodes.append(small_rational(a,bnd))
    if len(nodes) == d-1:
        minima = []
        for j,u in enumerate([sp.Integer(0)]+nodes):
            vals = [(-1)**j*u.q**d*q.eval(-u) for q in Q]
            assert min(vals)>0
            minima.append(min(vals))
        total += len(Q)
        print("rank",k+1,"degree counts",dict(Counter(q.degree() for q in Q)),
              "all strict separator signs verified",flush=True)
        if k <= 8:
            print("  t nodes outward from 0:",[-v for v in nodes],
                  "signed integer minima including 0:",minima)
            print("  Q_i ascending:",[list(reversed(q.all_coeffs())) for q in Q],flush=True)
print("certified coefficient polynomials:",total,flush=True)
```
