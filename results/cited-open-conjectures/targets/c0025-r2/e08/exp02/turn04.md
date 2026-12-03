```python
from fractions import Fraction as F
from collections import Counter
from itertools import permutations
from math import gcd, lcm

# Refine the Monster odd screen using the ATLAS prime centralizers
# C_M(u) = <u> x J, for u of order 17,19,23,31 respectively.
# If y in J has odd centralizer, then so does uy in M: u is a
# power of uy. Thus uy misses BOTH involution classes, independently
# of any fusion choice. Enumerate J exactly, rather than assuming
# every odd element has odd centralizer.
def compose(a,b):
    return tuple(a[i] for i in b)

def permorder(p):
    seen = set()
    n = 1
    for i in range(len(p)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = p[j], k+1
            n = lcm(n,k)
    return n

def alternating(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2 == 0

def gl32():
    ans = []
    for a,b,c in permutations(range(1,8),3):
        if a^b == c:
            continue
        ans.append(tuple((a if j&1 else 0) ^ (b if j&2 else 0)
                         ^ (c if j&4 else 0) for j in range(8)))
    return ans

parts = [(17,1,gl32()),(19,1,[p for p in permutations(range(5)) if alternating(p)]),
         (23,2,list(permutations(range(4)))),(31,2,list(permutations(range(3))))]
# For p || |M|, mass of all p-singular elements is k_p/p.
# These four primes have no order-2p in M, so the entire slices are odd.
base = {29:F(1,29),41:F(1,41),59:F(2,59),71:F(2,71)}
odd = sum(base.values())
used = set(base)
used.add(87)  # 87 is already included in the 29-singular slice
for p,k,J in parts:
    assert gcd(p,len(J)) == 1
    counts = Counter()
    for y in J:
        c = sum(compose(y,z)==compose(z,y) for z in J)
        if c%2:
            counts[permorder(y)] += 1
    pieces = {p*r:F(k*n,p*len(J)) for r,n in counts.items()}
    assert used.isdisjoint(pieces)
    used.update(pieces)
    odd += sum(pieces.values())
    print("M",p,"complement size",len(J),"odd-centralizer mass by order",
          {r:str(v) for r,v in sorted(pieces.items())})
print("M both types: odd subtotal",odd,"remaining gap",F(89,325)-odd)

# One further cyclic-centralizer slice: C_M(7A)=7 x He and
# C_He(15A)=15. An order-105 element has a unique 7-part, so
# ordinary conjugacy in this centralizer accounts for one M-class.
assert 105 not in used
odd += F(1,105)
print("including 105A:",odd,"gap",F(89,325)-odd)
# Independently, the regular unipotent in SL_3(3) has centralizer 9:
# I+bN+cN^2, b,c in F3. The centre of SL_3(3) is trivial.
# In C_M(13A)=13 x L3(3) this yields an odd-centralizer order-39
# class of centralizer 117. Count it once, not again via its 3-part.
assert 39 not in used
odd += F(1,117)
print("including order 39:",odd,"gap",F(89,325)-odd)

# For an independent check on the involution-type distinction:
# central involutions in 2.B cannot invert an odd element they
# centralize, and each odd class of B lifts to ONE odd class of 2.B.
# Identify the missing Monster 3-class via ATLAS centralizer orders:
# the 3-local subgroup of B of shape 3^(1+8).2^(1+6).U4(2).2 and
# (S3 x Fi22).2 have too much 3-part to lie in 3 x Th for many
# choices of prime; check divisibility directly for the 3-centralizers.
def prodexp(t):
    from math import prod
    return prod(p**e for p,e in t.items())
th = prodexp({2:15,3:10,5:3,7:2,13:1,19:1,31:1})
fi22 = prodexp({2:17,3:9,5:2,7:1,11:1,13:1})
u42 = 25920
for name,divisor in [("Fi22",fi22),("3^(1+8) extended by U4(2)",3**9*u42)]:
    print(name,"centralizer divisor incompatible with C_M(3C)=3 x Th:",
          (3*th)%divisor != 0)
```
