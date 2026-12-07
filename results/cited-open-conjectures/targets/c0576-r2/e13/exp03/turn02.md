```python
from itertools import product
from math import comb
from fractions import Fraction as F

T, marks = 63, (3, 12, 192)
def swap(H):
    return ((H & 341) << 1) | ((H & 682) >> 1)

# Columns before height expansion. Triple rows outside T have RHS one.
orbits = []
for H in range(1, 1024):
    J = swap(H)
    if H > J or H.bit_count() not in (3, 4, 5) or (H & T).bit_count() > 2:
        continue
    if H != J and (H & J).bit_count() > 2:
        continue
    orbits.append(tuple(sorted({H, J})))
triples = [t for t in range(1024) if t.bit_count() == 3 and t & T != t]
cover = [tuple(sum((t & H) == t for H in o) for t in triples) for o in orbits]
assert all(max(col) == 1 for col in cover)
assert all(any(row) for row in zip(*cover))
print("triple rows, block orbits:", len(triples), len(orbits))

def contained(H, c):
    return [i for i,L in enumerate(marks) if c[i] and H & L == L]

# Directly expand B_L and k_L in the supplied rank-four formulas.
def loss(b, I, c):
    v = b**3 + sum(2*c[i]**3 - 3*b*c[i]**2 for i in I)
    q = comb(b,3) + sum(2*comb(c[i]+1,3) - b*comb(c[i],2) for i in I)
    return v,q

for a,y,z in product((7,8,9),range(3),range(3)):
    c,h = (2,y,z),a-3
    vt,qt = loss(h,contained(T,c),c)
    v0 = a**3 - sum(3*a*x*x-2*x**3 for x in c) - vt
    q0 = comb(a-1,3) + sum((1-a)*comb(x,2)+2*comb(x+1,3) for x in c) - qt
    # Resource rows: outside T, sum_{H containing L}(b_H-c_L)
    # is at most 3 for either marked L in T, and a-z for 78.
    caps = (3,3,a-z)
    cols = []
    rates = [F(0)]*3
    for o in orbits:
        H = o[0]
        I = contained(H,c)
        inter = H & T
        ci = sum(x for L,x in zip(marks,c) if inter == L)
        for b in range(sum(c[i] for i in I), min(h,3+ci)+1):
            dv,dq = loss(b,I,c)
            gain = len(o)*(27*dq-dv)
            use = tuple(len(o)*(b-c[i]) if i in I else 0 for i in range(3))
            cols.append((gain,use))
            if gain > 0:
                # Bill an interior pair first, or 78 if there isn't one.
                owner = next(i for i in I if use[i])
                rates[owner] = max(rates[owner],F(gain,use[owner]))
    # Exact nonnegative linear combination of resource rows dominates
    # every column, without even needing triple-equality multipliers.
    assert all(g <= sum(r*u for r,u in zip(rates,use)) for g,use in cols)
    W = v0-27*q0+sum(r*n for r,n in zip(rates,caps))
    print((a,y,z),"columns",len(cols),"rates",tuple(map(str,rates)),
          "upper bound V-27Q",str(W),"excludes",W<28)
```
