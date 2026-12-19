```python
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb, factorial

# Couple the 5- and 7-column calculations using the SAME vertex.
# Fix a frame element v of order 5. Its 36 fixed vertices generate
# S9 in the full group, with A9 in the simple group (turn 10).
# Take u=(1 2 3 4 5 6 7) in this A9. Among the 36 pairs, its only
# fixed pair is {8,9}. Thus u is the good 7-type (21 fixed vertices).
# Every automorphism of <u> is induced in A9: correct the parity of
# a multiplier on the first seven labels by swapping the last two.
def parity(p):
    return sum(a>b for i,a in enumerate(p) for b in p[i+1:]) % 2

def multipliers(p):
    lifts = []
    for a in range(1,p):
        perm = [(a*i)%p for i in range(p)] + [p,p+1]
        if parity(perm):
            perm[-2:] = perm[-2:][::-1]
        assert not parity(perm)
        assert all(perm[(i+1)%p] == (perm[i]+a)%p for i in range(p))
        lifts.append(a)
    return lifts

au = len(multipliers(7))
assert au == 6
print("exact automizer order of good 7-subgroup:", au)

# Every Sylow 5-subgroup fixes exactly six vertices: construct one
# from v and a 5-cycle in that A9, which fixes the six pairs on the
# other four labels. If C_G(u) contained a Sylow 5-subgroup, choose
# one containing v. The centralizing u must fix all six of its fixed
# vertices (order 7), but v and u have just one common fixed vertex.
# Hence |C_G(u)|_5=5, and its kernel on the 21 vertices is 5-free,
# since its image contains A7. Conversely the kernel of C_G(v) on
# 36 vertices is 7-free: no order-7 element fixes more than 21.
assert comb(9-5,2) == 6 < 7 and comb(9-7,2) == 1

# Consequently the elements with v-type 5-part and order divisible
# by 7 are exactly those with good 7-part and order divisible by 5.
# In either direction the other prime is detected on the labels, and
# the centralizer's Sylow subgroups for that prime are all conjugate.
# Every such element fixes exactly one vertex, so contributes nothing
# to the zero sum. Compute its positive mass in two independent ways.
def types(n, lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for t in types(n-i,i):
            yield (i,)+t

def mixed_ratio(n, p, even):
    ans = F(0)
    for t in types(n):
        if p not in t or (even and (n-len(t))%2):
            continue
        assert comb(t.count(1),2)+t.count(2) == 1
        z = 1
        for i,m in Counter(t).items():
            z *= i**m*factorial(m)
        ans += F(1+int(even),z)
    return ans

for n,p in ((7,5),(9,7)):
    vals = [mixed_ratio(n,p,e) for e in (False,True)]
    assert vals == [F(1,p)]*2
    print(f"mixed image fractions in S{n}, A{n}:", vals)

mixed = F(6,7*au)*mixed_ratio(7,5,True)
av, = [a for a in (1,2,4) if F(4,5*a)*mixed_ratio(9,7,True)==mixed]
assert mixed == F(1,35) and av == 4
print("exact mixed mass with pi=1:", mixed, "good 5-automizer:", av)

# Refine turn 16 via fusion in the FULL Fischer group, without using
# an ATLAS class count. Its good 7-centralizer induces all of S7
# (the fixed vertices themselves induce the transpositions). Thus in
# turn 14's formula for the Sylow normalizer image, c=6 and a_U=6.
# Its order is 2*6*6=72: the entire split monomial group on Q=P/Z.
# It is transitive on the six non-axis directions. Whether the seven
# complements over a bad direction are conjugate to Z in the simple
# group is invariant in the full group: a full-group conjugator differs
# from a simple-group conjugator by an element normalizing Z, since
# the simple group is already transitive on Sylows. Thus ALL the bad
# directions fuse to Z or NONE do; they cannot be chosen independently.
def act(g,L):
    s,i,j=g
    x,y=(0,1) if L==7 else (1,L)
    if s:
        x,y=y,x
    x,y=x*pow(3,i,7)%7,y*pow(3,j,7)%7
    return (7,y) if not x else (y*pow(x,-1,7)%7,x)
def det(g):
    s,i,j=g
    return (-1)**s*pow(3,i+j,7)%7

full=list(product(range(2),range(6),range(6)))
assert {act(g,1)[0] for g in full}==set(range(1,7))
# Index at most two, and must still interchange axes. The only possible
# proper index-two kernels are parity of i+j, or parity of s+i+j.
opts={}
for name,A in [("full",full)]+[(f"index two, twist {e}",
          [g for g in full if (sum(g[1:])+e*g[0])%2==0]) for e in (0,1)]:
    az=len({det(g) for g in A})
    b=len(A)//az
    z=F(6,7*az)*(1-F(48,49*b))
    rem=set(range(8))
    regular_bad=F(0)
    can_fuse=True
    while rem:
        L=min(rem)
        rem -= {act(g,L)[0] for g in A}
        scalars={(act(g,L)[1],det(g)) for g in A if act(g,L)[0]==L}
        a=len({t for t,d in scalars})
        c=len(scalars)//a
        if L==0:
            assert a==au
            z+=F(6,7*a)*{3:F(1,9),6:F(11,36)}[c]
        else:
            regular_bad+=F(6,7*a)*(1-F(6,7*c))
            can_fuse &= all((t,pow(t,-1,7)) in scalars for t in range(1,7))
    opts[name]=[z+regular_bad]+([z] if can_fuse else [])
print("possible exact 7-zero masses by Sylow normalizer image:", opts)
seven=min(v for values in opts.values() for v in values)
five=min(F(4,5*av)*r for r in (F(385,1296), F(853,2592)))
known,gap=F(5474,37323),F(118669,933075)
print("remaining mass >=",seven+five,"versus",gap)
print("delta >=",known+seven+five,"excess >=",seven+five-gap)
assert seven>gap
```
