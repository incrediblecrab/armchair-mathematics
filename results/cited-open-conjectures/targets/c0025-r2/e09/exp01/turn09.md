```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import lcm

Ru = 2**14 * 3**3 * 5**3 * 7 * 13 * 29
target = F(89, 325)

# ATLAS local inputs for Ru: one class of elements of order 3,
# N(<3A>) = 3.A6.2^2, with quotient by <3A> isomorphic to
# Aut(A6), and Ru contains elements of order 24. Determine the
# 24-mass without choosing an outer-involution label for A6.
# The subgroup centralizing <3A> has index 2 in the normalizer
# (the generators of <3A> are conjugate). Its quotient by <3A>
# is therefore one of the three index-two subgroups of PΓL2(9).

# F9 = F3[i], i^2=-1, encode a+bi as a+3b.
def add(x,y):
    return (x%3+y%3)%3 + 3*((x//3+y//3)%3)
def neg(x):
    return (-x%3) + 3*((-(x//3))%3)
def mul(x,y):
    a,b,c,d=x%3,x//3,y%3,y//3
    return (a*c-b*d)%3 + 3*((a*d+b*c)%3)
inv = {x:next(y for y in range(1,9) if mul(x,y)==1) for x in range(1,9)}
squares = {mul(x,x) for x in inv}
def frob(x):
    return x%3 + 3*((-(x//3))%3)
def order(p):
    seen=set()
    out=1
    for i in range(len(p)):
        if i not in seen:
            j,k=i,0
            while j not in seen:
                seen.add(j)
                j,k=p[j],k+1
            out=lcm(out,k)
    return out

hist = Counter()
for a,b,c,d in product(range(9),repeat=4):
    if next((x for x in (a,b,c,d) if x),0) != 1:
        continue
    det=add(mul(a,d),neg(mul(b,c)))
    if not det:
        continue
    for f in (0,1):
        p=[]
        for x in range(10):
            if x==9:
                u,v=a,c
            else:
                y=frob(x) if f else x
                u,v=add(mul(a,y),b),add(mul(c,y),d)
            p.append(mul(u,inv[v]) if v else 9)
        assert len(set(p))==10
        hist[int(det not in squares),f,order(p)] += 1
assert sum(hist.values())==1440

counts=[]
for r,s in [(1,0),(0,1),(1,1)]:
    sub=Counter()
    for (d,f,n),k in hist.items():
        if (r*d+s*f)%2==0:
            sub[n]+=k
    assert sum(sub.values())==720
    counts.append(sub[8])
    print("Aut(A6) index-two kernel", (r,s), "order-8 elements", sub[8])

# Each order-8 element in the quotient has exactly one order-8
# lift through the central C3. Multiplication by either generator
# gives an order-24 element with recoverable 3-part. A zero count
# is impossible for the actual kernel because Ru has order 24.
possible = sorted({F(2*k,3*1440) for k in counts if k})
print("Ru possible exact masses of order 24:", [str(x) for x in possible])
m24=min(possible)

# H=PSU3(5):2, the involution inducing the field automorphism.
# The projective unitary maximal tori have exponents dividing
# 6, 8 and 7, so the socle has no 12 and H has no 24.
# A Singer 7 has three eigenvalues with exponents {1,-5,25}
# up to scaling the exponents by a unit mod 7. The field
# automorphism raises eigenvalues to the fifth power. Its spectrum
# is not conjugate to the original one, so no outer element
# centralizes it. Here the order-7 lift through the central C3
# is unique; no projective scalar ambiguity remains. The inner
# centralizer is an odd torus, hence H has no order 14 either.
exps={(-5)**i%7 for i in range(3)}
assert len(exps)==3 and exps!={5*i%7 for i in exps}
assert all(n%12 for n in (6,8,7))
h=2*5**3*(5**3+1)*(5**2-1)//3
assert Ru%h==0 and h%13 and h%29

# Turn 7 supplied 3/28 of order 14, 1/13 of 13-singular
# elements, and 2/29 of order 29. None overlaps order 24.
terms=[F(3,28), F(1,13), F(2,29), m24]
delta=sum(terms)
D=Ru*delta
assert D.denominator==1 and delta>target
print("Ru / U3(5):2 index",Ru//h,"disjoint terms",list(map(str,terms)),
      "delta >=",delta,"D >=",D,"325*Dmin-89*|Ru| =",325*D-89*Ru)
```
