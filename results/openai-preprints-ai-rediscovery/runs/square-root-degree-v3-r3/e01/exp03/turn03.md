```python
from fractions import Fraction as F
from math import comb
from itertools import product

B = [comb(12,w) for w in range(13)]
def interpolate(h):
    nodes = (6,5,4)
    def mean(z):
        total = F(0)
        for j,a in enumerate(nodes):
            term = (1-F(2*h[j],B[j]))*F(z,a)
            for b in nodes:
                if a != b:
                    term *= F(z*z-b*b,a*a-b*b)
            total += term
        return total
    H = [B[w]*(1-mean(6-w))/2 for w in range(13)]
    L = sum((12-2*w)*(B[w]-2*H[w]) for w in range(13))/4096
    return H[3:6]+[L]

base = interpolate([0,0,0])
columns = [interpolate([int(i==j) for i in range(3)]) for j in range(3)]
aff = [[c] + [v[k]-c for v in columns] for k,c in enumerate(base)]
for label,row in zip(("H3","H4","H5","L"),aff):
    print(label, "affine coefficients (constant, H0, H1, H2):", *row)

values = set()
for h in product(range(2), range(13), range(67)):
    a,b,c,L = [sum(x*y for x,y in zip(row,(1,*h))) for row in aff]
    if all(v.denominator==1 and 0<=v<=B[w] for w,v in zip((3,4,5),(a,b,c))):
        values.add(L)
print("Top three distinct integral-profile singleton sums:", sorted(values)[-3:])
```
