```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import gcd, prod

M = 2**46 * 3**20 * 5**9 * 7**6 * 11**2 * 13**3 * prod((17,19,23,29,31,41,47,59,71))
K = 3 * 2**21 * 3**16 * 5**2 * 7**3 * 11 * 13 * 17 * 23 * 29

# ATLAS 17-local input: one class 17A, with centralizer 17 x L3(2).
# The order-3 elements in L3(2) are conjugate. They are Monster 3A
# because 17 divides |C_M(3A)| and the 17-part of |M| is just 17.
S = set()
for a,b,c in product(range(1,8), repeat=3):
    s = tuple((a if i&1 else 0) ^ (b if i&2 else 0) ^ (c if i&4 else 0)
              for i in range(8))
    if len(set(s)) == 8:
        S.add(s)
e = tuple(range(8))
def mul(s,t):
    return tuple(s[i] for i in t)
def pw(s,n):
    r = e
    while n:
        if n & 1:
            r = mul(r,s)
        s = mul(s,s)
        n //= 2
    return r
def order(s):
    return next(i for i in range(1,169) if pw(s,i)==e)
assert len(S)==168 and M % 17**2 != 0 and K % 17 == 0
assert M//(17*168*16) % 17 == 1
threes = {s for s in S if order(s)==3}
subgens = [(s,pw(s,2)) for s in threes if s<pw(s,2)]
todo = set(S)
rows = []
while todo:
    h = min(todo)
    cl = {mul(t,mul(h,pw(t,order(t)-1))) for t in S}
    assert cl <= todo
    todo -= cl
    n = order(h)
    cc = sum(mul(h,s)==mul(s,h) for s,si in subgens)
    ii = sum(mul(h,s)==mul(si,h) for s,si in subgens)
    status = "centralizer" if cc else "inversion only" if ii else "miss"
    m = 17*n
    # In additive 17-coordinates the 17-part of a cube root must be
    # 3^-1 mod 17. Its other coordinate v lies in L3(2) since the root
    # commutes with its cube, hence with the 17-part of the cube.
    roots = None
    if gcd(m,6)==1:
        roots = sum(17*order(v)==3*m and pw(v,3)==h and pw(v,m) in threes for v in S)
        assert bool(roots) == (status != "miss")
    c = 17*(168//len(cl))
    rows.append((m,c,cc,ii,status,roots))
m17 = Counter()
for m,c,cc,ii,status,roots in sorted(rows):
    m17[status] += F(1,c)
    print("17-part section: order",m,"|C_M|",c,"central/inverted subgroups",(cc,ii),
          status,"3m-root count for coprime test",roots)
assert sum(m17.values()) == F(1,17)
print("17-section masses:", dict(m17))

# Determine the 29-section without assuming a centralizer order. ATLAS:
# one 29-class; 29 divides neither involution centralizer (2.B and
# 2^(1+24).Co1). Hence C_M(x) = C29 x L with L odd, and max Monster
# order 119 forces every nonidentity element of L to have order 3.
# The unique 29-class means the automizer has order 28.
candidates = [3**b for b in range(21)
              if M % (29*28*3**b)==0 and M//(29*28*3**b) % 29 == 1]
assert candidates == [3] and K % 29 == 0
# Thus the unique C3 in C_M(x) is a 3A subgroup, throughout this section.
print("29-section: |L| candidates", candidates, "classes (order,centralizer)",
      [(29,87),(87,87),(87,87)], "all centralizer hits; mass", F(1,29))
print("order-87 roots of fixed 29A element with 29th power 3A:",
      sum(3*a%29==1 and b!=0 for a,b in product(range(29),range(3))))
absent = sum(F(k,p) for p,k in [(19,1),(31,2),(41,1),(47,2),(59,2),(71,2)])
# Include order 119 via 17, not again via 7A.
lb = absent + F(3,92) + F(41,880) + m17["miss"]
print("certified disjoint deranging mass", lb, "excess", lb-F(89,325))
print("fixed-point mass at most", 1-lb, "versus threshold", F(236,325))
```
