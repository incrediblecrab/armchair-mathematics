```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
from sympy import ZZ
from sympy.polys.rings import ring

K, q = ring("q", ZZ)
one, zero = K.one, K.zero

@cache
def gb(n, k):
    if k == 0 or k == n:
        return one
    return gb(n-1, k-1) + q**k * gb(n-1, k)

@cache
def fh(c, a, b, R):
    if R == 0:
        return (one,), (one,)
    rows = [[zero for _ in range(r+1)] for r in range(R)]
    for i, j, k in product(range(c+1), range(a+1), range(b+1)):
        r = i+j+k
        if r >= R:
            continue
        n = gb(c,i)*gb(a,j)*gb(b,k)*q**((c-i)*(j+k))
        for e, v in enumerate(fh(i,min(j,k),max(j,k),r)[0]):
            rows[r][e] = rows[r][e] + n*v
    F, H = [zero]*(R+1), [zero]*R
    for r, row in enumerate(rows):
        d = R-r
        for e, v in enumerate(row):
            u = v if d % 2 else -v
            for z in range(e,e+d):
                H[z] = H[z] + u
                F[z] = F[z] + u
            F[e+d] = F[e+d] + u
    assert H == H[::-1] and F == F[::-1]
    return tuple(F), tuple(H)

def D(c,a,b):
    return comb(c,2)+comb(a,2)+comb(b,2)+c*(a+b)

def gamma(H):
    n = len(H)-1
    g = []
    for z in range(n//2+1):
        g.append(H[z] - sum((v*comb(n-2*j,z-j) for j,v in enumerate(g)),zero))
    return g

mults = [Counter() for _ in range(3)]
examples = {(1,1,5),(2,2,3),(3,1,5)}
nshapes = 0
for c,a,b in product(range(1,4),range(1,6),range(1,6)):
    if a>b:
        continue
    for h in range(3):
        R = c+a+b-h
        if R<5:
            continue
        g = gamma(fh(c,a,b,R)[1])
        E = max(v.degree() for v in g)
        measured = [int(v.get((E,),0)) for v in g]
        types = []
        for i,j,k in product(range(c+1),range(a+1),range(b+1)):
            if i+j+k >= R:
                continue
            cost = comb(c-i,2)+comb(a-j,2)+comb(b-k,2)+c*(a+b-j-k)
            types.append((cost,i,j,k))
        low = min(z[0] for z in types)
        best = [(i,j,k) for cost,i,j,k in types if cost==low]
        assert E == D(c,a,b)-low and all(i+j+k==R-1 for i,j,k in best)
        predicted = [sum(comb(j,z)*comb(k,z) for i,j,k in best)
                     for z in range(len(g))]
        assert predicted == measured
        m = R-1-2*max(z for z,v in enumerate(measured) if v)
        mults[h][m] += 1
        nshapes += 1
        if (c,a,b) in examples:
            print("(c,a,b,R)",(c,a,b,R),"q degree",E,
                  "leading gamma coefficients",measured,
                  "limit multiplicity at -1",m)
print("symbolic shapes",nshapes)
for h,counts in enumerate(mults):
    print("truncations",h,"limiting -1 multiplicity : shape count",sorted(counts.items()))
```
