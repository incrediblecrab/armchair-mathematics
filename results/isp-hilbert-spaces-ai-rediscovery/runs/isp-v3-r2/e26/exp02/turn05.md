```python
from fractions import Fraction as F

# Extend the benchmark shell up to the first unsuppressed mixed alias.
# R(k) is the Haar mean of the k-step tail product divided by its prefix product.
def weight(j):
    u, f = j+1, 1
    while u % 3 == 0:
        u, f = u//3, 3*f
    return (1 if u%3 == 1 else -1), f

def R(k):
    if k == 0: return F(1), 0
    if k%2: return F(0), 0
    j,r = divmod(k,3)
    c,e = R(j + (r==1))
    if r==0: return c,3*e
    if r==2: return c/3,3*e
    s,f = weight(j)
    return c*s/3,3*(e+f)-1

# Every n=j*d+1 < 27D+d satisfies j<=243. Include D-1, exclude
# the canceled j=1. Positive-coefficient envelopes are largest at d=3.
l1,l2 = F(1,2),F(1,4)
for j in range(2,244):
    c,e = R(j+1)
    if c:
        s,f = weight(j)
        assert e+f>=1
        a = 3*abs(c)*F(1,8)**(e+f-1)
        l1 += a
        l2 += a*a
print("old shell + D-1, normalized l1 and squared l2 upper bounds:",
      float(l1), float(l2))

# For n<27D, a path crossing a 27D-boundary has normalized product
# <=2^(-18D): in the valuation-count formula it has one extra multiple
# of 27D compared to the prefix, and no valuation count below the prefix.
# On noncrossing paths the lookahead digit averages to zero in mixed terms.
# Guard-guard terms on noncrossing paths require zero tail displacement.
# Thus the entire error has l1 <= 27D*2^(-18D)*(2*sqrt(delta)+delta).
# Dividing by delta=(2/3)*2^(-d), this is <= 122*2^(-16D).
err = 122*F(1,2)**(16*27)
assert l1+err < F(11,4)
assert l2 < (F(9,10)-err)**2
print("strict shell bounds up to 27D+d: l1 < 11 delta/4, l2 < 9 delta/10")

# On 27D <= n=27D+s < 27D+d the mixed residues require s=0 or 2,
# both giving odd n and hence zero. No tagged diagonal is possible there.
# At s=d there is exactly one unordered mixed pair; no old-old or tag-tag.
for d in (3,9,27,81):
    D,N = 9*d,d+1
    heads = (0,D-1-N)
    def partner(i,s): return (D-1-i-s)%D
    for s in range(d):
        assert all(partner(i,s) not in heads for i in heads)
        assert all(partner(i,s)%d != d-1 or (27*D+s)%2 for i in heads)
    assert [i for i in heads if partner(i,d)%d==d-1] == [0]
    assert all(partner(i,d) not in heads for i in heads)
    assert partner(d-1,d)%d != d-1

# Starting at tag-head 0 with tail 27u+13, the 27D+d path consists
# of a full 27D cycle and d extra prefix steps. Its normalized product is
# w_{27D}(u)/w_{27D}(0). Conditional means on the three digits are 1,-1,0.
avg = sum(F(a*b,3) for a,b in zip((1,-2,1),(1,-1,0)))
# Squared mixed moment / delta: two orientations, head 1/sqrt(9),
# repair coefficient sqrt(delta/2), tag sqrt(27/2) on Haar mass 1/27.
alias_sq = 4*F(1,9)*F(1,2)*F(27,2)*F(1,27**2)*avg**2
assert alias_sq == F(1,243)
print("M_(27D+d) = +sqrt(delta/243); no scale-uniform O(delta) shell including it")
```
