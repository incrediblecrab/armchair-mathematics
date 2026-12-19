```python
from math import comb, prod
from functools import lru_cache

@lru_cache(None)
def mac(v, i):
    s = 0
    for j in range(i, 0, -1):
        if not v:
            break
        a = j
        while comb(a+1, j) <= v:
            a += 1
        v -= comb(a, j)
        s += comb(a+1, j+1)
    return s

# Only universal Macaulay and strict quartic growth, no linkage/profile
# filters. All tests are necessary conditions, not realizability assumptions.
def enum(h):
    yield h
    i = len(h)-1
    cap = min(27-sum(h), mac(h[-1],i)-(i>=3))
    for x in range(1,cap+1):
        yield from enum(h+(x,))

P = [(1,)]+[h for n in range(1,5) for h in enum((1,n))]
def layer(h,i): return h[i] if i<len(h) else 0
def g(h,k): return sum(h[k+1:])
for k,j in [(4,1),(4,2),(5,1)]:
    v = [h for h in P if g(h,k)>=j]
    print("degree, deficiency, minimum length, minimum at embedding dimension four:",
          k,j,min(map(sum,v)),min(sum(h) for h in v if h[1]==4))
print("failure at degree five: max H(3), max quaternary h(3):",
      max(sum(h[:4]) for h in P if g(h,5)>=2),
      max(h[3] for h in P if g(h,5)>=2 and h[1]==4))

def ci(ds):
    c = [1]
    for d in ds:
        c = [sum(c[max(0,i-d+1):i+1]) for i in range(len(c)+d-1)]
    return c

# Uniform ternary proof: a failing trace has H(3)<=18<20, hence
# a cubic. Its (3,4,4) link has at least two quadratic equations.
c = ci((3,4,4))
zmin, H2max = sum(c)-27, sum(c[:3])-2
print("ternary (3,4,4) CI layers; residual min length, max H(2):",c,zmin,H2max)
assert len(c)-1-5-1 == 2 and H2max==8
print("two coprime quadrics length cap:",prod((2,2,4)),
      "two with a common linear factor cap:",prod((4,4))+4)
assert zmin > max(prod((2,2,4)),prod((4,4))+4)

# Now every trace has g(5)<=1. Enumerate only complementary lengths
# and deficiencies, without requiring the two profiles to glue.
C=[h for h in P if layer(h,1)<=3 and g(h,5)<=1]
B_by_len={k:[h for h in P if sum(h)==k] for k in range(28)}
pairs=[(c,b) for c in C for b in B_by_len[27-sum(c)]
       if g(c,5)+g(b,4)>=2]
print("all deficient cuts: max trace length, max trace deficiency:",
      max(sum(c) for c,b in pairs),max(g(c,5) for c,b in pairs))
# In embedding dimension four a nonzero hyperplane cut has h_C(1)=3.
plane=[(c,b) for c,b in pairs if layer(c,1)==3 and layer(c,3)>=4]
print("plane-curve cuts: possible (trace length, residual length, residual embedding dim):",
      sorted({(sum(c),sum(b),b[1]) for c,b in plane}))
assert all(b[1]<4 and sum(b)>12 for c,b in plane)
```
