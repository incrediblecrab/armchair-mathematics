```python
from math import comb
from fractions import Fraction
from itertools import product

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def search():
    slices = triples = newton_fail = newton_equal = 0
    closest = witness = None
    for h in range(8):
        for u in range(7):
            for v in range(u, 7):  # swapping (u,b) and (v,d) is a symmetry
                allocations = [(h-j-k, j, k, C(u,j)*C(v,k))
                               for j in range(min(h,u)+1)
                               for k in range(min(h-j,v)+1)]
                for r in [*range(11), 25, 100, 1000, 10**6]:
                    if h > r+u+v:
                        continue
                    # P,Q count the x choices in (b+x)^(h-j),(d+x)^(h-k).
                    W = [[sum(C(r,i)*w*C(h-j,P)*C(h-k,Q)
                              for i,j,k,w in allocations)
                          for Q in range(h+1)] for P in range(h+1)]
                    for B,D in product(range(h+u+1),range(h+v+1)):
                        row = [0]*(2*h+1)
                        for P in range(max(0,h-B), min(h,h+u-B)+1):
                            left = C(u,B-h+P)
                            for Q in range(max(0,h-D), min(h,h+v-D)+1):
                                row[P+Q] += left*C(v,D-h+Q)*W[P][Q]
                        nz = [z for z,c in enumerate(row) if c]
                        if not nz:
                            continue
                        slices += 1
                        lo, hi = nz[0], nz[-1]
                        if len(nz) != hi-lo+1:
                            print("GAP", (r,u,v,h,B,D), row)
                            return
                        for z in range(lo+1,hi):
                            a,b,c = row[z-1:z+2]
                            triples += 1
                            if b*b < a*c:
                                print("LC DEFECT", (r,u,v,h,B,D,z), row)
                                return
                            k, n = z-lo, hi-lo
                            lhs, rhs = k*(n-k)*b*b, (k+1)*(n-k+1)*a*c
                            newton_fail += lhs < rhs
                            newton_equal += lhs == rhs
                            if closest is None or b*b*closest.denominator < a*c*closest.numerator:
                                closest = Fraction(b*b,a*c)
                                witness = (r,u,v,h,B,D,z,a,b,c)
    print("nonzero x-slices, interior triples:", slices, triples)
    print("ordinary LC failures and support gaps: 0")
    print("stronger Newton inequalities: failures, equalities:", newton_fail, newton_equal)
    print("smallest ordinary LC ratio:", closest, "at (r,u,v,h,B,D,z,left,center,right):", witness)
    print("u=m-S, v=l-T; arbitrary S,T only scale and translate these x-slices.")

search()
```
