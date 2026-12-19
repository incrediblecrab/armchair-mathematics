```python
from itertools import combinations
from functools import reduce
from operator import xor
from math import comb
import numpy as np

# Lift test for profiles missed by the packing. Work at complementary
# length 18, target T. A second way to make an even switch is to choose
# between two WHOLE equal-parity pairs with divided labels b,b':
# this consumes four indices, selects two, and switches by 2(b^b').
# Combine these switches with the proposed parallel-pair switches.

def rank(vs):
    piv = {}
    for x in vs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def arank(vs):
    return rank(x ^ vs[0] for x in vs)

# If the divided labels B have affine rank six and 7<=m<=11, choose
# t independent parallel-pair directions from the distinct leftover
# parities O. Reserve an affine frame of O first. If the current span
# has dimension j, each of its cosets holds at most 2^j available
# endpoints. More cross-coset pairs than outside directions forces
# a repeated outside direction, hence a disjoint parallel-pair gadget.
def mincross(a, j):
    q, r = divmod(a, 1 << j)
    return comb(a, 2) - q*comb(1 << j, 2) - comb(r, 2)

for m in range(7, 12):
    n = 46-2*m
    s = (m-1)//2
    t = 6-s
    margins = []
    for j in range(t):
        a = n-7-4*j
        margin = mincross(a, j) - (64-(1 << j))
        assert margin > 0
        margins.append(margin)
    assert m >= 2*s+1 and n-4*t >= 13
    print("full-rank B: pairs", m, "parallel gadgets", t,
          "whole-pair switches", s, "cross-pair margins", margins,
          "ordinary pool", n-4*t)

# Modulo the t directions, B spans dimension s and has >=2s+1
# indexed labels. There are s independent disjoint differences:
# take a largest independent matching. If deficient, all unused
# points lie in one coset of its span; some matched edge lies outside.
# Two of >=3 unused points agree modulo the other edge directions
# (index two in the span). Pair them with the outside endpoints;
# the resulting two differences augment the matching.
#
# The s whole-pair switches thus complement the t parallel directions.
# Multilinearity chooses orientations of the t gadgets giving six
# independent even switches. These gadgets select 12 terms. Select
# six more from the ordinary pool: its affine span is preserved by
# the reserved frame, and its 6-layer fills its direction space
# (independent matching there; pad to six with unused fixed terms).
# The required parity belongs to this space: T has parity XOR(O),
# an even sum, and each gadget selects two terms of O or a whole pair.
# Hence the target T is covered. This argument needs no 42-term base.

# Exercise this on genuinely NONPACKABLE, four-free inputs. The
# only point outside x_6=0 occurs twice, but three direction bases
# require three disjoint crossings. Use binary lifts; a four-zero
# would require four equal binary tuples, which do not occur.
# Enumerate a family of near-hyperplane profiles, not just one lift.
def elem(x):
    return sum(((x >> i) & 1) << (2*i) for i in range(6))

U = np.arange(4096, dtype=np.int64)
def subtract_perm(g):
    # Predecessor x-g in six independent base-four digits.
    p = np.zeros(4096, dtype=np.int64)
    for i in range(6):
        p |= ((((U >> (2*i)) - (g >> (2*i))) & 3) << (2*i))
    return p

def coefficient(S):
    gs = [elem(x) for x in S]
    T = sum((sum((g >> (2*i)) & 3 for g in gs) % 4) << (2*i) for i in range(6))
    # Every intermediate entry is <= binom(46,18) < 2^63.
    assert comb(46,18) < 2**63
    dp = np.zeros((19,4096), dtype=np.int64)
    dp[0,0] = 1
    for g in gs:
        dp[1:] += dp[:-1,subtract_perm(g)]
    assert int(dp[18].sum()) == comb(46,18)
    return int(dp[18,T])

for m in range(7,12):
    # m=7 needs 39 distinct sites if all multiplicities <=2; instead
    # use triples in the hyperplane. O has exactly 46-2m odd sites.
    # m=7: all 32 plane sites odd; m>7: omit the last 2m-14 sites.
    n = 46-2*m
    frame = [0,1,2,4,8,16]
    O = frame + [x for x in range(32) if x not in frame][:n-6]
    assert len(set(O)) == n
    vals = []
    for offset in range(12):
        optional = [x for x in range(32) if x not in frame]
        extra = [optional[(offset+j) % len(optional)] for j in range(m-7)]
        B = frame + extra + [32]
        S = O + B + B
        assert len(S) == 46 and arank(B) == 6 and max(S.count(x) for x in S) <= 3
        assert sum(x >= 32 for x in S) == 2
        vals.append(coefficient(S))
        if m == 7:
            break
    print("nonpackable binary lifts: m",m,"tested",len(vals),
          "unrestricted N18^T range",min(vals),max(vals),"first",vals[0])
```
