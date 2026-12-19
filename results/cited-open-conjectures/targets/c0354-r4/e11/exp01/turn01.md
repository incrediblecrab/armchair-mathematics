```python
from math import comb
from functools import cache
from collections import Counter

@cache
def L(d, h):
    return sum(comb(d, k) for k in range(min(d, h) + 1))

@cache
def factor(t, extra):
    h = extra // 2
    return (1 << (extra % 2)) * L(t + 2*h, h)

def product(p, q, s):
    return max(factor(p, e) * factor(q, s-e) for e in range(s+1))

ij = [(k-j, j) for k in range(4) for j in range(k+1)]
bounds = [product(1+2*i, 1+2*j, 8-2*(i+j)) for i,j in ij]
assert bounds == [256,130,130,46,36,46,10,8,8,10]
# The mixed anchor bounds need only slack 4 and slack 2.
# Saturated rows force a product. For an unsaturated table, rescore at
# (1,1): Harris gives 2^s. At slack 4 each row has at most one unit of
# cap, so (3,3) multiplies its weight by at most 2. At slack 2 caps vanish.
assert 16 * 2 <= bounds[4] and 4 <= bounds[7]
# The other anchor bounds have a parameter 1, so (1.1) applies.
print("Newton indices and verified anchor bounds:", list(zip(ij, bounds)))

basis = [(1, x, comb(x,2), comb(x,3)) for x in range(767)]
initial = []
ties = 0
for p in range(1,767):
    a = basis[p-1]
    by_j = [sum(b*a[i] for (i,k),b in zip(ij,bounds) if k == j)
            for j in range(4)]
    for q in range(1,p+1):
        u = sum(c*v for c,v in zip(by_j,basis[q-1]))
        m = product(p,q,8)
        if u > m:
            initial.append((p,q,m,u))
        ties += (u == m)
print("initial tested, strict survivors, upper-bound ties:",
      766*767//2, len(initial), ties)
print("initial p range and counts:", sorted(Counter(p for p,q,m,u in initial).items()))

# For each difference D_ij use every reachable positive integer anchor.
# Propagate exact Pascal identities as upper bounds along both axes.
# Direct bounds on positive-order differences use the lower-slack maxima
# from the research log. Degree four differences vanish identically.
P = max((p for p,q,m,u in initial), default=1)
Q = max((q for p,q,m,u in initial), default=1)
U = {}
for k in range(3,-1,-1):
    for j in range(k+1):
        i = k-j
        t = [[0]*(Q+1) for _ in range(P+1)]
        for x in range(1,P+1):
            for y in range(1,Q+1):
                candidates = []
                if k or min(x,y)==1:
                    candidates.append(product(x+2*i,y+2*j,8-2*k))
                if x>1:
                    candidates.append(t[x-1][y] + (U[i+1,j][x-1][y] if k<3 else 0))
                if y>1:
                    candidates.append(t[x][y-1] + (U[i,j+1][x][y-1] if k<3 else 0))
                t[x][y] = min(candidates)
        U[i,j] = t
left = sorted(((p+q+8,p,q,m,U[0,0][p][q]) for p,q,m,u in initial
               if U[0,0][p][q] > m))
print("after multi-anchor propagation:", len(left))
print("survivor ranges (p,min q,max q,count):",
      [(p,min(qs),max(qs),len(qs)) for p in sorted({z[1] for z in left})
       for qs in [[q for n,a,q,m,u in left if a==p]]])
print("smallest n first (n,p,q,M,upper):", left[:25])
```
