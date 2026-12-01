```python
from math import comb
from itertools import permutations
import sympy as sp

u = sp.symbols("u")
R = 16
U = sp.Poly(u, u, domain=sp.ZZ)
one = U**0
zero = one-one
power = [U**i for i in range(R*R+1)]
C = [[one]]
for n in range(1,R+1):
    C.append([one]+[C[n-1][j-1]+power[j]*C[n-1][j] for j in range(1,n)]+[one])

# w[e] weights the smallest letter e in the first increasing block
# of a permutation of 0,...,n-1.
W = {}
identities = 0
for ell in range(1,R+1):
    w = [one]*ell
    for n in range(ell,R+1):
        k = n-ell
        W[n,k] = w
        for d in range(1,n+1):
            actual = sum((w[e]*power[n-d-e]*C[n-1-e][d-1]
                          for e in range(n-d+1)),zero)
            target = C[n][d] - (power[d*ell]*C[k][d] if d<=k else zero)
            assert actual == target, (n,k,d)
            identities += 1
        w = [(one-power[e])*(w[e-1] if e else zero)
             + power[e]*(w[e] if e<n else zero) for e in range(n+1)]
print("Symbolic weighted first-block identities in Z[u]:",identities,flush=True)

# Check the entire flag h-vector against direct weighted permutations,
# not just its collection of stable-set sums.
checked = 0
for n in range(2,9):
    q = 2
    v = sp.Rational(1,q)
    Cq = [[int(p.eval(q)) for p in row] for row in C[:n+1]]
    size = 1<<(n-1)
    by_first = [[0]*size for _ in range(n)]
    for p in permutations(range(n)):
        des = sum(1<<j for j in range(n-1) if p[j]>p[j+1])
        inv = sum(a>b for h,a in enumerate(p) for b in p[h+1:])
        by_first[p[0]][des] += q**inv
    for k in range(1,n):
        beta = []
        for mask in range(size):
            ranks = [j for j in range(1,n) if mask & (1<<(j-1))] + [n]
            d = ranks[0]
            cnt = Cq[n][d] - (Cq[k][d] if d<=k else 0)
            for a,b in zip(ranks,ranks[1:]):
                cnt *= Cq[n-a][b-a]
            beta.append(cnt)
        for h in range(n-1):
            for mask in range(size):
                if mask & (1<<h):
                    beta[mask] -= beta[mask^(1<<h)]
        w = [p.eval(v) for p in W[n,k]]
        assert all(sum(a*row[m] for a,row in zip(w,by_first)) == beta[m]
                   for m in range(size))
        checked += size
print("Individual flag h-entries matched:",checked)
print("Affine first-letter weights (original, before complement), r=5, q=2:",
      [str(p.eval(sp.Rational(1,2))) for p in W[5,4]])
```
