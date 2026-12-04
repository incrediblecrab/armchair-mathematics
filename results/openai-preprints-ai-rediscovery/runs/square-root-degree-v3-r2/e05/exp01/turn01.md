```python
from math import comb
from fractions import Fraction

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def cap(n,b):
    return min((Fraction(C(n,j), C(n-7,j-b)),j)
               for j in range(n+1) if C(n-7,j-b))

print("Uniform (5,2), entire-layer upper bounds:")
for n in range(12,37):
    q,j = cap(n,2)
    print(n, j, q.numerator//q.denominator, end="; ")
print()
print("Regular positive-pair graphs passing layer and pair-count bounds:")
for n in range(7,107):
    for d in range(1,min(11,n-1)+1):
        m=n*d//2
        if n*d%2 or m<53 or m>10*d+1 or m>cap(n,2)[0]: continue
        print(n,d,m)
print("Mixed (7-b,b) profiles: first arity allowed by all layers, at target score 53")
for z in [0,1]:
    for v in range(14):
        e=53-3*z-2*v
        for n in range(7,2*e+v+8):
            if all(sum(t*C(n-7,j-b) for b,t in enumerate((z,v,e)))<=C(n,j)
                   for j in range(n+1)):
                print((z,v,e,n),end=" "); break
    print()
```
