```python
from functools import lru_cache
from itertools import combinations
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

# Hodge-star the marked-column indices. In exterior degree one, write F_i(b)
# for the coefficient indexed by the omitted column i (with its cofactor sign).
# Test a closed-form lift for the horizontal part sum_i F_i(b) = 0.
R, q = ring("q", ZZ)

@lru_cache(None)
def comps(n, d):
    if n == 1:
        return [(d,)]
    return [(v,) + a for v in range(d + 1) for a in comps(n - 1, d - v)]

def add(a, j, k):
    return a[:j] + (a[j] + k,) + a[j+1:]

def supp(a):
    return sum(1 << j for j, v in enumerate(a) if v)

def check(n, m, r, B):
    u = [1 + q*x for x in r]
    w = [[x + q*m*v for v in range(B+1)] for x in u]
    axes = range(n)
    num = maxdeg = 0
    for Utuple in combinations(axes, B+1):
        U = sum(1 << j for j in Utuple)
        proper = sorted((S for S in range(1, U) if S & U == S),
                        key=int.bit_count, reverse=True)
        den = {S: q*m*B + sum(u[i] for i in Utuple if S >> i & 1)
               for S in proper}
        common = R.one
        for d in den.values():
            common *= d
        H = {U: common}
        for S in proper:
            z = -sum(u[i] * H[S | (1 << i)] for i in Utuple if not S >> i & 1)
            H[S] = z.exquo(den[S])
        F = {}
        for b in comps(n, B):
            mask = supp(b)
            f = [w[i][b[i]] * H.get(mask | (1 << i), R.zero) for i in axes]
            assert sum(f) == 0
            F[b] = f
            maxdeg = max([maxdeg] + [v.degree() for v in f if v])
        # These coordinates, one for each U, form a diagonal minor.
        for V in combinations(axes, B+1):
            i = V[0]
            b = tuple(int(j in V and j != i) for j in axes)
            assert F[b][i] == (u[i]*common if V == Utuple else R.zero)
        for k in range(1, B+1):
            for a in comps(n, B-k):
                terms = [F[add(a, j, k)] for j in axes]
                for i in axes:
                    assert sum(w[j][a[j]] * terms[j][i] for j in axes) == 0
                for i, j in combinations(axes, 2):
                    assert w[j][a[j]]*terms[j][i] == w[i][a[i]]*terms[i][j]
        num += 1
    assert num == comb(n, B+1)
    return num, maxdeg

for n, m, r in [(4, 1010, (447,458,925,650)),
                (5, 1010, (63,215,256,523,69))]:
    for B in range(1, n):
        print("n,m,B", n, m, B, "(independent polynomial lifts, max degree)",
              check(n,m,r,B), flush=True)
```
