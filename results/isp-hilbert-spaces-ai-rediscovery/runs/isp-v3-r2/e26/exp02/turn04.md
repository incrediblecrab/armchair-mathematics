```python
from fractions import Fraction as F
from collections import defaultdict

# R_z(k) = mean(B_k)/b_k in a tail whose first weight is z.
# Codes (c,e) denote c*z**e. Removing the low trit replaces z by z**3.
def w(k):
    t, e = k+1, 1
    while t % 3 == 0:
        t, e = t//3, 3*e
    return (1 if t%3 == 1 else -1), e

def R(k):
    if k == 0: return F(1), 0
    if k%2: return F(0), 0
    j,r = divmod(k,3)
    c,e = R(j + (r==1))
    if r==0: return c,3*e
    if r==2: return c/3,3*e
    s,f = w(j)
    return c*s/3,3*(f+e)-1

# Exact worst-case bounds for d >= 3, since all absolute-value coefficients
# are nonnegative and z=2**(-d) <= 1/8.
l1,l2 = defaultdict(F),defaultdict(F)
l1[0],l2[0] = F(1,2),F(1,4)  # D-1
for j in range(2,63):
    c,e = R(j+1)
    if c:
        s,f = w(j)
        b,k = 3*s*c,e+f-1
        assert k>=0
        l1[k] += abs(b)
        l2[2*k] += b*b
def at(p,z): return sum(c*z**e for e,c in p.items())
print("shell l1 coefficients:", sorted(l1.items()))
print("shell l2^2 coefficients:", sorted(l2.items()))
assert at(l1,F(1,8)) < F(16,9) and at(l2,F(1,8)) < F(5,8)

# For an arbitrary real D-head x, at qD+n, 0<=n<D, a nonwrapped
# path acquires multiplier R(q); wrapped paths have a factor mean(B_(q+1)).
# In particular the following copies survive *every* fresh balanced repair,
# not just the first one: tagged cross terms vanish throughout these bands.
for q in (2,6):
    assert R(q)==(F(1,3),0) and R(q+1)[0]==0
print("unavoidable children, units |corrected moment|:",
      {"D-1":F(1,2), "2D+N":R(2)[0], "6D+N":R(6)[0]})
birth = F(1,2)+R(2)[0]+R(6)[0]
assert birth == F(7,6)
print("generation masses if all children are eventually repaired:",
      [birth**g for g in range(6)])
print("one ray following D-1 only: sum of squared repair norms / initial defect =",
      1/(1-F(1,2)))
```
