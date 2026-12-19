```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import isqrt
from collections import Counter

# Complete the missing hub parameters k=0,1,2,3 for the same sweep.
q = F(8,13)
r = q + 1/q
# With unit value on [u,v], extend r-harmonically down each branch.
# A tail of t edges ending at a hub with three leaves has response b_t.
b = 1/(r-3/r)
for _ in range(6):
    b = 1/(r-b)
assert 0 < 1/(r-b) <= b < r  # hence b_t <= b_7 for every t >= 7
a = F(0)
for _ in range(3):
    a = 1/(r-a)
assert 1+b+a < r  # site sum: segment neighbor + outer tail + arm
# Shorter arms and fewer hub leaves only reduce the responses.
# The resulting positive supervector proves R <= r.

@cache
def layouts(d,s):
    sites = [u for u in range(1,d) if abs(2*u-d)<=8]
    return tuple((u,j,v,l) for u,v in combinations(sites,2)
                 for j,l in product(range(1,4),repeat=2)
                 if j+l==s and (u,j,v,l)<=(d-v,l,d-u,j))

def above(d,k,t,m,h):
    S = 1 << h
    assert m >= 2*S
    Q = S*S
    hub = (m*m-k*Q,m)
    special = {0:hub,d:hub}
    for u,j in zip(t[::2],t[1::2]):
        a,b = 1,m
        for _ in range(j):
            a,b = b,m*b-Q*a
        special[u] = (b,a)
    a,b,old,sgn,c = 0,1,1,1,0
    for i in range(d+1):
        A,B = special.get(i,(m,1))
        a,b,old = b,A*b-((old*B*a) << (2*h)),B
        if b:
            new = 1 if b>0 else -1
            c += new != sgn
            sgn = new
    return c

target = 100
totals = Counter()
direct_orders = []
for n in range(35,200):
    M = max((k-1)**(n-2*k-2) for k in range(3,(n-2)//2+1))
    # R > 2+1/162 since each tree contains Y(1,2,6) (Lemma 5.1).
    # If beta <= 2 the gap is > 1/162. Otherwise N1,N2 >= 4.
    # Lemmas 6.2,6.4 with upper argument r and p_i(w_i)>=1/sqrt(h_i)
    # give the second bound; 2/(R*q)>1 covers a vertex center.
    lower = min(F(1,162),F(2,n)*(1-q*q)**2*q**(n-8))
    easy = lower*lower*M > target**2
    if not easy:
        direct_orders.append(n)
        h = (M.bit_length()+1)//2+2
        S = 1 << h
        width = isqrt(target**2*S*S//M)+1
        assert width**2*M > target**2*S*S
    for k,s in product(range(4),range(2,7)):
        d = n-2*k-s-1
        cases = layouts(d,s)
        assert all(min(u,d-v)>=7 for u,j,v,l in cases)
        if easy:
            totals["center bound"] += len(cases)
            continue
        for t in cases:
            # Find a rational interval of width > target/sqrt(M) wholly
            # between the second and first adjacency eigenvalues.
            lo,hi = 2*S, (r.numerator*S)//r.denominator+1
            while hi-lo>1:
                x = (lo+hi)//2
                c = above(d,k,t,x,h)
                if c>=2:
                    lo = x
                elif c==0:
                    hi = x
                elif (above(d,k,t,x+width,h)==1 or
                      (x-width>=2*S and above(d,k,t,x-width,h)==1)):
                    break
                else:
                    # An interior point too near both boundaries would
                    # imply a gap <= 2*width/S: isolate explicitly instead.
                    raise ArithmeticError(("tight interval",n,k,d,t))
            else:
                raise ArithmeticError(("no interior point",n,k,d,t))
            totals["exact inertia"] += 1
print("k=0..3; certified ratio >",target,"method counts",dict(totals))
print("orders needing inertia",direct_orders)
print("combined layout count for every admissible k:",1215814+sum(totals.values()))
```
