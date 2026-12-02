```python
from itertools import product
from math import comb, factorial
from fractions import Fraction
import numpy as np

A = 64
M = A + 3*9 - 6
fac = [factorial(k) for k in range(M+1)]
falling = [[1]]
for k in range(M):
    p = falling[-1]
    falling.append([u - k*v for u, v in zip([0]+p, p+[0])])

def coefficients(values):
    # Return m! times the monomial coefficients, in ascending degree.
    m = len(values)-1
    out = [0]*(m+1)
    diffs = values
    for k in range(m+1):
        weight = diffs[0] * (fac[m] // fac[k])
        for j, v in enumerate(falling[k]):
            out[j] += weight*v
        diffs = [y-x for x, y in zip(diffs, diffs[1:])]
    return out

def direct_counts(b, T):
    # Independent check: grow multichains of ideals in the actual shifted
    # diagram. A state records the included prefix length in each row.
    starts = (b+1, 2, 3, 4)
    widths = (A, b, b-2, b-4)
    dims = tuple(w+1 for w in widths)
    prefix = np.indices(dims, sparse=True)
    valid = np.ones(dims, dtype=bool)
    for i in range(4):
        for j in range(i+1, 4):
            for col in range(max(starts[i], starts[j]),
                             min(starts[i]+widths[i], starts[j]+widths[j])):
                valid &= ((prefix[j] <= col-starts[j]) |
                          (prefix[i] > col-starts[i]))
    ways = np.zeros(dims, dtype=object)
    ways[0, 0, 0, 0] = 1
    counts = []
    for t in range(T+1):
        counts.append(ways[:, b, b-2, b-4].tolist())
        if t < T:
            for axis in range(4):
                ways = ways.cumsum(axis=axis)
            ways[~valid] = 0
    return counts

best = None
for b in range(6, 10):
    n = 3*b-6
    T = A+n+1
    direct = direct_counts(b, T)
    ideals = [(x,y,z) for x,y,z in product(range(b+1), range(b-1), range(b-3))
              if (not y or x > y) and (not z or y > z)]
    sub = [[j for j,(u,v,w) in enumerate(ideals) if u<=x and v<=y and w<=z]
           for x,y,z in ideals]
    sup = [[] for _ in ideals]
    for i, js in enumerate(sub):
        for j in js:
            sup[j].append(i)
    F = [[int(sum(I)==0) for I in ideals]]
    G = [[int(sum(I)==n) for I in ideals]]
    for t in range(1,T+1):
        f, g = F[-1], G[-1]
        F.append([sum(f[j] for j in js) for js in sub])
        G.append([sum(g[j] for j in js) for js in sup])
    omit_c = [i for i,I in enumerate(ideals) if I[0]<b]
    H = [[]]
    for t in range(1,T+1):
        H.append([sum(F[h-1][i]*G[t-h+1][i] for i in omit_c)
                  for h in range(1,t+1)])
        assert H[t][0] == F[t][-1] == G[t][0]

    linear, bad_arms = [], []
    signs = [0,0,0]  # negative, zero, positive, excluding the constant
    for a in range(1,A+1):
        m = a+n
        arm = [comb(d+a-1,a-1) for d in range(T)]
        values = [sum(v*arm[t-h] for h,v in enumerate(H[t],1))
                  for t in range(m+2)]
        assert values == [direct[t][a] for t in range(m+2)]
        p = coefficients(values[:-1])
        assert p[0] == 0 and p[-1] > 0 and sum(p) == fac[m]
        assert sum(v*(m+1)**k for k,v in enumerate(p)) == fac[m]*values[-1]

        control = coefficients([F[t][-1]*comb(t+a-1,a) for t in range(m+1)])
        assert min(control) >= 0 and control[0] == control[1] == 0

        linear.append(Fraction(p[1],fac[m]))
        for v in p[1:]:
            signs[1+(v>0)-(v<0)] += 1
        neg = [k for k,v in enumerate(p) if v<0]
        if neg:
            bad_arms.append(a)
            if best is None or (a,b) < best[:2]:
                k = neg[0]
                best = (a,b,k,Fraction(p[k],fac[m]),values[:-1])

    print("b =", b, "ideals =", len(ideals), "signs(-,0,+) =", signs,
          "first negative arm =", next(iter(bad_arms),None))
    print("  linear at a=1,64:", str(linear[0]), str(linear[-1]),
          "; strict decreases:", sum(x>y for x,y in zip(linear,linear[1:])),
          "of 63; Omega(2) at a=1,64:", direct[2][1], direct[2][64])

if best is None:
    print("No negative coefficient in the 256 shapes.")
else:
    a,b,k,v,counts = best
    print("Shortest counterexample: lambda =", (b+a,b,b-2,b-4), "mu =", (b,),
          "a =", a, "b =", b, "degree =", k, "coefficient =", str(v))
    print("Omega(0),...,Omega(m) =", counts)
```
