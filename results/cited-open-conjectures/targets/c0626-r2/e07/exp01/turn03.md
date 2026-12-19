```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb, prod

# Universal pairing step: check the exterior-product identity over Z on
# formal basis vectors, so it remains valid after any substitution mod 5.
e = [tuple(int(i == j) for j in range(4)) for i in range(4)]
def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))
def wedge(x, y):
    return tuple(x[i]*y[j]-x[j]*y[i] for i, j in combinations(range(4), 2))
x, y, z, w = e
lhs = tuple(2*t for t in wedge(sub(x,z), sub(y,z)))
rhs = tuple(map(sum, zip(*(wedge(sub(a,w), sub(b,c))
                           for a,b,c in [(x,y,z),(y,z,x),(z,x,y)]))))
assert lhs == rhs
print("formal wedge identity, coefficients on both sides:", lhs, rhs)

# Designate thirteen full sites, also in the single-deficit profile.
# For affine rank d <= 5, use d independent pairs, four picks per pair.
for d in range(6):
    assert 0 <= 30-4*d <= 4*(13-2*d)
print("rank 0..5 residual demand/capacity:",
      [(30-4*d,4*(13-2*d)) for d in range(6)])

P = list(product(range(5), repeat=2))
for a,b in [(4,2),(3,3)]:
    # Rank 6: six independent full pairs. Translate the leftover full
    # site to zero. Test the zero target in the one-dimensional quotient.
    line = []
    for A,B in product(range(5), repeat=2):
        n = sum(comb(4,h)*comb(a,i)*comb(b,j)
                for h,i,j in product(range(5),range(a+1),range(b+1))
                if h+i+j == 6 and (A*i+B*j)%5 == 0)
        line.append(n)
    print("exceptional capacities", (a,b), "rank 6: cases, holes, minimum:",
          len(line), line.count(0), min(line))

    # Rank 7: straighten seven independent edges on the thirteen full
    # sites until all thirteen labels occur. Exactly one vertex repeats:
    # five isolated pairs plus a triangle basis (two incident edges).
    # Contract the five pairs. Translate/normalize the remaining full
    # triple to 0,(1,0),(0,1). Test every exceptional placement and target.
    caps = (4,4,4,a,b)
    choices = [(s,prod(comb(c,k) for c,k in zip(caps,s)))
               for s in product(*(range(c+1) for c in caps)) if sum(s)==10]
    records = []
    placements = product(P,repeat=2) if a != b else combinations_with_replacement(P,2)
    for A,B in placements:
        n = [0]*25
        for (_,h,k,i,j),weight in choices:
            u = (h+i*A[0]+j*B[0])%5
            v = (k+i*A[1]+j*B[1])%5
            n[5*u+v] += weight
        assert sum(n) == comb(18,10)
        records.append((n.count(0),min(n),A,B,P[n.index(min(n))]))
    print("rank 7: configurations, target checks, hole histogram, minimum example:",
          len(records),25*len(records),dict(Counter(r[0] for r in records)),
          min(records,key=lambda r:r[1]))
    assert min(line)>0 and all(r[0]==0 for r in records)
```
