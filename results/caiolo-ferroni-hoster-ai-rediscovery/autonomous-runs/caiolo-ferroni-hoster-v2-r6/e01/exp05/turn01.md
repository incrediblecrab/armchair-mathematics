```python
from functools import cache
from math import gcd
import sympy as sp
from sympy.polys.rings import ring

R, u, v = ring("u,v", sp.ZZ)
q = 2 + u

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

def gamma(m):
    @cache
    def flags(K, L, mask):
        if not mask:
            return R.one  # the bottom occurs once
        r = mask.bit_length()
        rest = mask ^ (1 << (r-1))
        total = R.zero
        for l in range(1, L+1):
            k = r-l
            if 0 <= k <= K:
                count = gaussian(K, k) * q**((K-k)*l)
                if (l, L) == (1, 2):
                    count *= m
                total += count * flags(k, l, rest)
        return total

    beta = [flags(5, 2, mask) for mask in range(64)]
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if mask & bit:
                beta[mask] = beta[mask] - beta[mask ^ bit]
    g = [R.zero for _ in range(4)]
    for S in range(32):  # stable subsets of ranks 1,...,5; complement in 1,...,6
        if not (S & (S << 1)):
            j = S.bit_count()
            g[j] = g[j] + beta[63 ^ S]
    return g

def disc(g):
    d, c, b, a = g  # ascending powers of the gamma variable
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def at(P, U, V=0):
    return sum(int(z)*U**i*V**j for (i,j), z in P.items())

A, B = gamma(2), gamma(3)
slope = [b-a for a,b in zip(A,B)]
E = [a+(q-1)*s for a,s in zip(A,slope)]  # m=q+1
assert E == gamma(q+1)

# m=(2+(q+1)v)/(1+v). By homogeneity, D=(1+v)^4 disc(G).
D = disc([a+v*e for a,e in zip(A,E)])
print("D coefficient certificate: v-degree, u-degree range, term count, min coefficient, negative count")
for j in range(5):
    terms = [(i,int(z)) for (i,k),z in D.items() if k == j]
    if terms:
        print(j, (min(i for i,z in terms),max(i for i,z in terms)),
              len(terms), min(z for i,z in terms), sum(z<0 for i,z in terms))
    else:
        print(j, "zero")
print("G endpoint coefficient minima in u:",
      [[min(map(int,p.values())) for p in row] for row in (A,E)])

m = sp.symbols("m")
for Q in (2,3,5,11,101):
    base = [at(p,Q-2) for p in A]
    step = [at(p,Q-2) for p in slope]
    g = [a+(m-2)*s for a,s in zip(base,step)]
    delta = sp.Poly(disc(g),m)
    print("q =", Q, "disc real-root isolators (interval, multiplicity):",
          delta.intervals(eps=sp.Rational(1,1000)),
          "roots in [2,q+1]:", delta.count_roots(2,Q+1),
          "sign at 2:", sp.sign(delta.eval(2)))
    if Q <= 3:
        print("  G at m=2, coefficient of (m-2):",base,step)
        M = 2 if Q == 2 else 3
        print("  sample q,m,G ascending,disc:", Q,M,
              [int(h.subs(m,M)) for h in g],delta.eval(M))
    for M in range(2,Q+2):
        if delta.eval(M) < 0:
            print("COUNTEREXAMPLE q,m,G ascending,disc:",Q,M,
                  [int(h.subs(m,M)) for h in g],delta.eval(M))
            break
```
