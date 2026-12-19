```python
from fractions import Fraction as F
from functools import cache
from math import prod

def gl(j):
    return prod(2**j - 2**i for i in range(j))

def moment(t):
    return prod(1 + 2**i for i in range(1, t + 1))

def polynomial_mean(k):
    # P_k(x) = product (4^i-x)/(4^i-1), evaluated by its moments.
    c = [1]
    den = 1
    for i in range(1, k + 1):
        a = 4**i
        c = [a*u-v for u,v in zip(c+[0], [0]+c)]
        den *= a-1
    return F(sum(v*moment(t) for t,v in enumerate(c)), den)

def bracket(J, k):
    # Valid for m > J+k, k odd. The upper bound also covers dim F > J:
    # a totally singular such F contains a singular (J+1)-space.
    assert k % 2
    weight = sum(F(1, 2**j*gl(j)) for j in range(J+1)) / 2
    tail = F(1, 2**(J+1)*gl(J+1))
    return polynomial_mean(k)*weight, polynomial_mean(k-1)*weight + tail

threshold = F(89,325)
plus_min = F(3547381,10967040)
minus_min = F(4321,13440)
lo, hi = bracket(3,5)
print("m>=9: lower",lo,"margin over rank-4 plus",lo-plus_min,
      "margin over rank-3 minus",lo-minus_min)
assert lo > plus_min > minus_min > threshold

lo, hi = bracket(6,9)
scale = 10**16
print("m>=16: enclosing interval in units 10^-16:",
      lo*scale//1, -((-hi*scale)//1))
print("width",hi-lo)

# Independent rank-3 enumeration in Sp itself, not an orthogonal subgroup.
# Bits 2i,2i+1 are a hyperbolic pair. Q_v = Q_0 + B(v,-);
# its Arf invariant is Q_0(v).
n = 6
V = tuple(range(1 << n))
def q(x):
    return ((x & (x >> 1)) & 21).bit_count() % 2

def b(x,y):
    return q(x^y) ^ q(x) ^ q(y)

values = [[q(x)^b(v,x) for x in V] for v in V]
all_forms = (1 << len(V))-1
plus = sum(1 << v for v in V if not q(v))
minus = all_forms ^ plus
masks = [[sum(1 << v for v in V if values[v][1 << i] == values[v][x])
          for x in V] for i in range(n)]

@cache
def pairs(W):
    return [(x,y,tuple(z for z in W if not b(x,z) and not b(y,z)))
            for x in W for y in W if b(x,y)]

@cache
def enumerate_bases(i, W, forms):
    if i == n:
        assert forms
        return (1, int(not forms & plus), int(not forms & minus))
    total = dp = dm = 0
    for x,y,U in pairs(W):
        t,p,m = enumerate_bases(i+2, U, forms & masks[i][x] & masks[i+1][y])
        total += t
        dp += p
        dm += m
    return total,dp,dm

order,dp,dm = enumerate_bases(0, V, all_forms)
print("rank-3 direct |Sp|", order)
for name,mask,D in [("+",plus,dp),("-",minus,dm)]:
    x = F(D,order)
    print("target",name,"degree",mask.bit_count(),"D",D,"delta",x,"margin",x-threshold)
assert (order,dp,dm) == (1451520,469700,466668)
```
