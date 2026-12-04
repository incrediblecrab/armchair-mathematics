```python
from fractions import Fraction as F
from itertools import permutations
from math import prod

# Reuse the outward-rounded moment boxes, not their midpoints.
boxes = [
 (23104993115418970788933810430339006,23104993115418970788933810430339022),
 (37172599285269686164866262471725,37172599285269686164866262471756),
 (144173931400973279695381556072,144173931400973279695381556118),
 (663031680252990869873272051,663031680252990869873272113),
 (3213664150616601216102078,3213664150616601216102155),
 (15876934514910153518937,15876934514910153519029),
 (79033257240467379058,79033257240467379164)]
# H_ij = 200^(i+j) m_(i+j). Round its entries outward in units of 10^-12.
S = 10**12
M = [(l*200**k*S//10**36, -(-h*200**k*S//10**36))
     for k,(l,h) in enumerate(boxes)]
print("10^12 * scaled moments:", M)

def minor(n,shift):
    lo = hi = 0
    for p in permutations(range(n)):
        l = h = 1
        for i,j in enumerate(p):
            x,y = M[i+j]
            t = shift if i==j else 0
            choices = (l*(x-t),l*(y-t),h*(x-t),h*(y-t))
            l,h = min(choices),max(choices)
        if sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)) % 2:
            l,h = -h,-l
        lo,hi = lo+l,hi+h
    return lo,hi

for d in [10**k for k in range(3,10)]:
    shift = S//d
    bounds = [minor(n,shift) for n in range(1,5)]
    if all(l>0 for l,_ in bounds):
        print("H - I/%d positive definite by Sylvester:" % d)
        for n,(l,h) in enumerate(bounds,1):
            print("  minor",n,"in [%d,%d] / 10^%d"%(l,h,12*n))
        # For p=1+a*x+b*x², the coefficient columns of p,xp in the
        # 200*x basis start with (1,a/200), (0,1/200). Their Gram
        # determinant is >= 1/200² by Cauchy-Binet; H >= I/d thus
        # gives the following floor for the filtered 2-by-2 determinant.
        print("strict uniform determinant floor:", F(1,(200*d)**2))
        break
else:
    raise AssertionError("no coercivity certificate")
```
