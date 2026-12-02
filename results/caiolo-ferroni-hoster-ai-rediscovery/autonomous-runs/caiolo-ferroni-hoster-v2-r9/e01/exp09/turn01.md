```python
from math import comb, factorial
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, u, v = ring("u,v", ZZ)
m, q = 6 + u, 2 + v
types = sorted(((c, k) for c in range(3) for k in range(7-c)), key=sum)

# Compress incidence functions by summing each row over target types.
# S = Z^sgn, T = (Z^rev)^sgn, K = T^{-1} S.
# Definitions 2.4 and 3.1 give H* = A^{-1} T, A = (S-xT)/(1-x).
# Thus A_ij = Z_ij (-1)^d (1+x+...+x^d).
# B[c,k] is the bottom row of A^{-1}, divided by binom(m,k).
B = {}
for C, K in types:
    r = C + K
    if r == 0:
        B[C, K] = [R.one]
        continue
    p = [R.zero for _ in range(r+1)]
    for (c, k), b in B.items():
        if c > C or k > K:
            continue
        d = r - c - k
        gauss = q + 1 if (c, C) == (0, 1) else R.one
        w = (-1)**(d+1) * comb(K, k) * gauss * q**((2-C)*(K-k))
        for i, a in enumerate(b):
            z = w*a
            for j in range(d+1):
                p[i+j] += z
    B[C, K] = p

# The unique top contributes T_i,top - A_i,top =
# (-1)^(d+1) (1+x+...+x^(d-1)) for each proper source i.
h = [R.zero for _ in range(7)]  # coefficients of 720 H*
for (c, k), b in B.items():
    d = 7-c-k
    w = R.one * ((-1)**(d+1) * (720 // factorial(k)))
    for j in range(k):
        w *= m-j
    for i, a in enumerate(b):
        z = w*a
        for j in range(d):
            h[i+j] += z

assert h == h[::-1]
g = []
for i in range(4):
    g.append(h[i] - sum((g[j]*comb(6-2*j, i-j) for j in range(i)), R.zero))
a, b, c, d = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def constant(p):
    return int(p.get((0, 0), 0))

def stats(p):
    return dict(bidegree=(max(i for i,j in p), max(j for i,j in p)),
                nonzero=len(p), negative=sum(z < 0 for z in p.values()),
                min_nonzero=int(min(p.values())), constant=constant(p))

print("At (m,q)=(6,2):")
print("H ascending:", [constant(p)//720 for p in h])
print("gamma ascending:", [constant(p)//720 for p in g])
print("gamma discriminant:", constant(D)//720**4)
for i, p in enumerate(g):
    print("720 gamma_"+str(i), stats(p))
print("720^4 discriminant in u=m-6,v=q-2:", stats(D))
if any(z < 0 for z in D.values()):
    print("First negative terms:", sorted((ij,int(z)) for ij,z in D.items() if z<0)[:8])
    for Q in (2,3,4,5,7,8,9,11,13,16,25,64,256,1024):
        coeff = [sum(z*(Q-2)**j for (k,j),z in D.items() if k==i)
                 for i in range(25)]
        print("q", Q, "negative shifted-m coefficients", sum(z<0 for z in coeff),
              "constant sign", (coeff[0]>0)-(coeff[0]<0))
```
