```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod

mu = (7, 4, 2, 1)
n, D = sum(mu), 20

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for rest in partitions(n-a, a):
            yield (a,) + rest

parts = list(partitions(n, n))
lower = [a for a in parts if a != mu and
         all(s <= sum(mu[:i]) for i, s in enumerate(accumulate(a), 1))]
shapes = lower + [mu]
targets = [i for i, a in enumerate(shapes) if len(a) >= 3 and a[2] >= 3]

# Murnaghan-Nakayama in beta numbers: s_a = sum_r chi(a,r) p_r / z_r.
@cache
def chi(a, r):
    if not r:
        return int(not a)
    L = len(a)
    beta = tuple(x + L-1-i for i, x in enumerate(a))
    ans = 0
    for i, b in enumerate(beta):
        h = b-r[0]
        if h < 0 or h in beta:
            continue
        moved = sorted(beta[:i] + beta[i+1:] + (h,), reverse=True)
        rest = tuple(x-L+1+j for j, x in enumerate(moved) if x-L+1+j > 0)
        sign = (-1)**sum(h < x < b for x in beta)
        ans += sign * chi(rest, r[1:])
    return ans

F = factorial(n)
w = [F // prod(a**m * factorial(m) for a, m in Counter(r).items()) for r in parts]
X = [[chi(a, r) for r in parts] for a in shapes]
XT = list(zip(*X))
for i, row in enumerate(X):
    wr = [x*y for x, y in zip(row, w)]
    for j in range(i+1):
        assert sum(x*y for x, y in zip(wr, X[j])) == F*(i == j)

# A power-coordinate vector stores z_r [p_r]f, always an integer here.
def power(v):
    return [sum(x*y for x, y in zip(col, v)) for col in XT]

def negative_lower_projection(u):
    wu = [x*y for x, y in zip(w, u)]
    v = []
    for row in X[:-1]:
        a, rem = divmod(-sum(x*y for x, y in zip(row, wu)), F)
        assert rem == 0
        v.append(a)
    return v + [0]

# At t=0 the Gram multiplier in (2.1) is G_r=prod_i(1-q^r_i);
# its t derivative is m_1(r) G_r. At q=t=0 the Schur Gram matrix is I.
G = []
for r in parts:
    g = [1] + [0]*n
    for a in r:
        for h in range(n, a-1, -1):
            g[h] -= g[h-a]
    G.append(g)
m1 = [r.count(1) for r in parts]

def gram_tail(history, d):
    return [sum(g[h]*history[d-h][j] for h in range(1, min(n, d)+1))
            for j, g in enumerate(G)]

# Orthogonality to every s_lambda strictly below mu determines each
# unknown Schur coefficient. The s_mu coefficient of P_mu is fixed at 1.
S0, S1, U0, U1 = [], [], [], []
for d in range(D):
    tail0 = gram_tail(U0, d)
    v0 = negative_lower_projection(tail0) if d else [0]*len(lower) + [1]
    u0 = power(v0)
    tail1 = gram_tail(U1, d)
    v1 = negative_lower_projection(
        [y + m*(x+z) for y, m, x, z in zip(tail1, m1, tail0, u0)])
    S0.append(v0)
    S1.append(v1)
    U0.append(u0)
    U1.append(power(v1))

# The derivative of the integral-form factor is -sum_{leg=0} q^arm.
arms = [a-j for i, a in enumerate(mu)
        for j in range(1, a+1) if i+1 == len(mu) or j > mu[i+1]]
layers = {}
for i in targets:
    b0 = [v[i] for v in S0]
    b1 = [S1[d][i] - sum(b0[d-a] for a in arms if a <= d) for d in range(D)]
    layers[shapes[i]] = (b0, b1)

control = layers[(7, 3, 3, 1)]
assert control == ([0, 1] + [0]*18, [-1, -4, -1, -1] + [0]*16)
print("targets:", len(targets), "control B0,B1: q, -1-4q-q^2-q^3")

def normalized(b, d):
    return sum(b[h]*comb(d-h+n-1, n-1) for h in range(d+1))

def order(b):
    return next((d for d, a in enumerate(b) if a), D)

print("B0 starting degrees (degree: number of shapes):",
      sorted(Counter(order(b0) for b0, b1 in layers.values()).items()))
all_records = []
for k in range(3, 11):
    records = []
    for lam, (b0, b1) in layers.items():
        for d in range(k, 2*k):
            a, b = normalized(b0, d), normalized(b1, d-k)
            records.append((a+b, lam, k, d, a, b))
    neg = [r for r in records if r[0] < 0]
    pos = [r for r in records if r[0] > 0]
    print("k, negative, zero, positive, min_positive, max:",
          k, len(neg), len(records)-len(neg)-len(pos), len(pos),
          min((r[0] for r in pos), default=None), max(r[0] for r in records))
    if neg:
        r = min(neg)
        print("NEGATIVE (value,lambda,k,d,B0 contribution,B1 contribution):", r,
              "layers in ascending q degree:", layers[r[1]])
    all_records.extend(records)

from fractions import Fraction
affected = [r for r in all_records if r[4] > 0 and r[5] < 0]
if affected:
    worst = max(affected, key=lambda r: Fraction(-r[5], r[4]))
    print("largest fractional cancellation:", Fraction(-worst[5], worst[4]),
          "(value,lambda,k,d,B0 contribution,B1 contribution):", worst)
    print("its B0,B1 coefficient vectors:", layers[worst[1]])
print("total tested:", len(all_records),
      "positive B0 contributions cancelled exactly:",
      sum(r[0] == 0 and r[4] > 0 for r in all_records))
```
