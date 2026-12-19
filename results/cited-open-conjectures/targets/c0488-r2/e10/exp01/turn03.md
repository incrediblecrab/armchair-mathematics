```python
from itertools import product
from math import prod

p = 101
X = list(product(range(2), range(4), range(4), range(4)))
Y28 = [v for v in X if v[3] == 0 and (v[0] == 0 or v[2] <= 2)]
Y27 = [v for v in Y28 if v != (1, 3, 2, 0)]
T100 = [v for v in X if v not in Y28]
T101 = [v for v in X if v not in Y27]

def mons(d):
    return [a for a in product(range(d+1), repeat=4) if sum(a) <= d]

def rank(rows):
    piv = {}
    for row in rows:
        row = [x % p for x in row]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in piv:
                inv = pow(row[j], -1, p)
                piv[j] = [inv*x % p for x in row[j:]]
                break
            c = row[j]
            for k, x in enumerate(piv[j], j):
                row[k] = (row[k]-c*x) % p
    return len(piv)

def H(points, d):
    A = mons(d)
    return rank([prod(pow(x, e, p) for x, e in zip(v, a)) for a in A]
                for v in points)

for name, pts, ds in [('CI',X,(4,5)),('Y27',Y27,range(7)),
                      ('Y28',Y28,(5,)),('T101',T101,(4,)),('T100',T100,(4,))]:
    print(name, "length",len(pts),"Hilbert evaluations",[(d,H(pts,d)) for d in ds])

omega = sorted((a+(4-sum(a),) for a in mons(4) if 4 not in a[1:]), reverse=True)
w = omega[20-(4-1)-1]
print("paper tuple, bound",w,sum(w[i]*4**(3-i) for i in range(4)))

def quartics(v):
    u,i,j,k = v
    q = u*(u-1)
    K = (k-1)*(k-2)*(k-3)
    return ([q*prod(x**e for x,e in zip(v,a)) for a in mons(2)]
            + [prod(x-s for s in range(4)) for x in (i,j,k)]
            + [K*(u-1), K*(j-3)])

# Evaluation on the independent 5^4 grid is injective for affine
# degree <=4 polynomials, equivalently for their degree-four homogenizations.
print("rank of explicit quartic space",
      rank(quartics(v) for v in product(range(5),repeat=4)))
base = [v for v in X if not any(x % p for x in quartics(v))]
print("common zeros inside CI",len(base),"exactly complement of Y28",base==T100)
assert H(Y27,5)==26 and H(T101,4)==51 and H(T100,4)==50 and base==T100
```
