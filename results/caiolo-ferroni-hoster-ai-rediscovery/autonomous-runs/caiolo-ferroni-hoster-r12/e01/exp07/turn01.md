```python
from functools import cache
import sympy as sp
from sympy.polys.rings import ring

R, q, s = ring("q,s", sp.ZZ)
zero, one = R.zero, R.one

@cache
def gaussian(n, k, t):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k-1, t) + t**k * gaussian(n-1, k, t)

proper = sorted(((i,j) for i in range(5) for j in range(5) if i+j < 6),
                key=sum, reverse=True)
assert len(proper) == 19
# Solve A H = Z for the top column (Props. 4.6-4.7).
# A_ab = (-1)^d (1+x+...+x^d), Z_ab = (-x)^d on comparable flats.
# Keep all six coefficients to check reciprocity independently.
H = {None: [one] + [zero]*5}
for i,j in proper:
    d = 6-i-j
    row = [(-1)**d * one if k == d else zero for k in range(6)]
    for b,h in H.items():
        if b is None:
            e, n = d, one
        else:
            u,v = b
            if u < i or v < j:
                continue
            e = u+v-i-j
            n = gaussian(4-i,u-i,q) * gaussian(4-j,v-j,s)
        for k in range(6):
            row[k] = row[k] - (-1)**e * n * sum(h[k-min(k,e):k+1], zero)
    H[i,j] = row

h = H[0,0]
assert h == h[::-1]
a = h[0]
b = h[1]-5*a
c = h[2]-10*a-3*b
D = b*b-4*a*c
assert all(D.get((j,i),0) == v for (i,j),v in D.items())

def value(p,Q,S):
    return sum(int(v)*Q**i*S**j for (i,j),v in p.items())

def substitute(p,Q,S):
    return sum((v*Q**i*S**j for (i,j),v in p.items()), zero)

for Q,S in [(2,2),(2,3),(2,64),(64,64)]:
    print("q,s; gamma; D:", Q,S,tuple(value(p,Q,S) for p in (a,b,c)),value(D,Q,S))

for name,Q,S in [("raw",q,s),("quadrant",q+2,s+2),("ordered cone",q+2,q+s+2)]:
    P = substitute(D,Q,S)
    neg = [(ij,int(v)) for ij,v in P.items() if v < 0]
    print(name, "terms, negative terms, constant, min nonzero coefficient:",
          len(P),len(neg),int(P.get((0,0),0)),int(min(P.values())))
    if not neg:
        break
    print("first negative terms:", sorted(neg)[:5])

z = sp.Symbol("z")
for Q in [2,3,4,5,7,8,9,11,13,16,19,23,32,64]:
    coeff = [sum(int(v)*Q**i for (i,k),v in D.items() if k == j)
             for j in range(max(j for i,j in D)+1)]
    f = sp.Poly.from_list(coeff[::-1], z, domain=sp.ZZ)
    print("q =", Q, "D(q,2) sign =", sp.sign(f.eval(2)), "roots for s >= 2:",
          f.intervals(inf=2, eps=sp.Rational(1,10000)))
```
