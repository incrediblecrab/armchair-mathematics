```python
from fractions import Fraction as F
from math import prod
from collections import Counter

def remainder(f, h):
    while f.bit_length() >= h.bit_length():
        f ^= h << (f.bit_length() - h.bit_length())
    return f

def reciprocal(f):
    return int(bin(f)[2:][::-1], 2)

irreducibles = []
for d in range(1, 13):
    for f in range((1 << d) + 1, 2 << d, 2):
        if all(remainder(f, h) for h in irreducibles if 2*(h.bit_length()-1) <= d):
            irreducibles.append(f)

# Each entry is (half-dimension per copy, unitary or linear, polynomial).
blocks = []
for f in irreducibles:
    if f == 3:
        continue
    d = f.bit_length() - 1
    h = reciprocal(f)
    if f == h:
        assert d % 2 == 0
        blocks.append((d//2, "U", f))
    elif f < h and d <= 6:
        blocks.append((d, "L", f))
blocks.sort()

def orth_order(r, sign):
    if r == 0:
        assert sign == 1
        return 1
    return 2 * 2**(r*(r-1)) * (2**r-sign) * prod(4**i-1 for i in range(1, r))

def primary_mass(d, kind, k):
    q = 2**d
    eps = -1 if kind == "U" else 1
    return F(q**(k*(k-1)//2), prod(q**j-eps**j for j in range(1, k+1)))

def types(left, start=0, parts=()):
    yield left, parts
    for i in range(start, len(blocks)):
        d, kind, f = blocks[i]
        if d > left:
            break
        for k in range(1, left//d+1):
            yield from types(left-k*d, i+1, parts+((d,kind,f,k),))

for m in (4, 5, 6):
    O = orth_order(m, 1)
    G = O//2
    totals = Counter()
    rows = []
    for r, parts in types(m):
        sign = (-1)**sum(k for d,t,f,k in parts if t == "U")
        if r == 0 and sign == -1:
            continue
        # The centralizer of the odd part is O_{2r}^sign times its
        # primary GL/GU factors. Only its Dickson-even unipotents count.
        cu = F(2**(2*r*(r-1)), orth_order(r, sign))
        for d,t,f,k in parts:
            cu *= primary_mass(d,t,k)
        size = O*cu
        assert size.denominator == 1
        if any(t == "U" and k % 2 for d,t,f,k in parts):
            b = 2
        elif r or any(t == "L" and d % 2 for d,t,f,k in parts):
            b = 0
        else:
            b = 1
        n = int(size)
        rows.append((r,sign,tuple((hex(f),k) for d,t,f,k in parts),n,b))
        totals[b] += n
    assert sum(totals.values()) == G and totals[1] % 2 == 0
    D = totals[2] + totals[1]//2
    print("m, degree, |G|:", m, prod(2**i+1 for i in range(1,m)), G)
    print("odd-part strata:", len(rows), "element counts by b=0,1,2:", [totals[i] for i in range(3)])
    print("D, delta, 325D-89|G|:", D, F(D,G), 325*D-89*G)
    print("strata missing exactly one family:", [row for row in rows if row[-1]==1])
```
