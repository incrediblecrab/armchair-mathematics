```python
# Eliminate pinned branches with a singleton B or an eight-element A,
# without making any assumption about the missing traces on nine points.
# The eight-point bound used here is derived from an exact five-point check.
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

def cells(n,x):
    return [sum(1<<a for a in range(1<<n) if (a&x)==t)
            for t in range(1<<n) if (t&x)==t]

C=[cells(5,x) for x in range(32)]
inc=[sum(1<<b for b in range(32) if a&b not in (a,b)) for a in range(32)]
stats=Counter()
ratio=None
def visit(rem,H):
    global ratio
    sh=[x for x in range(32) if x.bit_count()<=2 and all(H&m for m in C[x])]
    h=[sum(x.bit_count()==s for x in sh) for s in range(3)]
    # For a shattered X, a member contained in X must equal X; dually
    # a member containing its complement must equal that complement.
    b=sum(x.bit_count()==2 and not H&((1<<x)|(1<<(31^x))) for x in sh)
    gap=20*h[0]+16*h[1]+10*h[2]-20*H.bit_count()
    stats[gap-5*b]+=1
    if b:
        val=Fraction(gap,20*b)
        ratio=val if ratio is None else min(ratio,val)
    while rem:
        bit=rem&-rem; rem-=bit
        visit(rem&inc[bit.bit_length()-1],H|bit)
visit((1<<32)-1,0)
print("five-point antichains, min scaled margin, tight, min unscaled gap/b:",
      sum(stats.values()),min(stats),stats[0],ratio)
assert min(stats)>=0

# Lift this check by 5+2. At s=2 discard the outside rank-two charge.
# If P is the whole two-cube, both singleton fibers count this inside
# two-set toward b: the doubleton fiber has a full witness, and the empty
# fiber an empty witness. The two discounts of 1/4 pay the lost 1/2.
C2=[cells(2,y) for y in range(4)]
for P in range(16):
    h=[sum(y.bit_count()==t and all(P&m for m in C2[y]) for y in range(4))
       for t in range(3)]
    assert sum(h)>=P.bit_count()
    assert h[0]+h[1]+int(P==15)>=P.bit_count()
inside=[Fraction(1),Fraction(4,5),Fraction(1,2)]
seven=[sum(comb(5,s)*inside[s]*comb(2,j-s)
           for s in range(3) if 0<=j-s<=2 and not (s==2 and j-s==2))
       for j in range(5)]
assert seven==[1,6,14,14,0]
# One more split by a single coordinate needs no loss or discount.
eight=[seven[j]+(seven[j-1] if j else 0) for j in range(5)]
print("seven- and eight-point rank totals",list(map(int,seven)),list(map(int,eight)))
assert eight==[1,7,20,28,14]

# H={ {p} } union F, where F lives on the eight points other than p.
# Sh(H) includes Sh(F) and {p}. A counted four-set cannot contain p.
# Thus b<=h4(H restricted to the eight points), NOT necessarily <=h4(F):
# the new singleton can supply a previously missing empty trace.
# Write t_j for shattered j-sets of H avoiding p, a downset containing the
# powerset of the pinned X. The eight-point certificate bounds 252|F| by
# sum_j v_j t_j. Replacing b by t4 gives the following lower margin.
v=[Fraction(252*w,comb(8,j)) for j,w in enumerate(eight)]
coef=[Fraction(w)-z for w,z in zip([252,224,189,144,84-42],v)]
print("singleton-branch lower margin = -28 + sum coef[j]*t[j]; coef =",coef)
# Downset normalized rank sizes decrease. Also t_j>=C(4,j) from the pin.
# Enumerate all integer profiles satisfying these necessary constraints;
# recursion only visits profiles obeying the normalized-shadow bound.
minimum=None;arg=None; tested=0
def profiles(t):
    global minimum,arg,tested
    j=len(t)
    if j==5:
        tested+=1
        val=-28+sum(a*b for a,b in zip(coef,t))
        if minimum is None or val<minimum:minimum,arg=val,t
        return
    hi=comb(8,j) if j==0 else t[-1]*comb(8,j)//comb(8,j-1)
    for k in range(comb(4,j),hi+1):
        profiles(t+(k,))
profiles(())
# A faster second verification uses 70*t3 >= 56*t4.
# The remaining coefficient of t3 is nonnegative.
reduced=coef[:4]
reduced[3]+=coef[4]*Fraction(comb(8,4),comb(8,3))
assert all(a>=0 for a in reduced)
print("profiles",tested,"minimum",minimum,"at",arg,
      "analytic bound",-28+sum(a*comb(4,j) for j,a in enumerate(reduced)))
assert minimum>=0
# Complementation preserves traces up to bitwise complements and swaps
# the central ownership flags; an eight-element A becomes a singleton.
types=[(i,j,c) for i in range(1,5) for j in range(1,5)
       for c in range(max(0,i+j-5),min(i,j-1)+1)]
closed=[k for k in types if k[0]==4 or k[1]==1]
print("unconditionally infeasible pin types",len(closed),closed,
      "; remaining",len(types)-len(closed))
```
