```python
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor, isqrt

# Strengthen the same deletion test: preserve the entire star of an original
# maximum-degree vertex c. While a cycle remains, delete its globally heaviest
# eligible edge uv (eligible = nonbridge not incident to c). Every cycle has
# an eligible edge. At either endpoint there is a second edge on a cycle.
# If eligible, it weighs no more than uv; if protected, its other endpoint
# is c, still of maximum degree, so it too weighs no more than uv.
#
# Consequently the upper bound on delta_R for this deletion is
# B(d,e) = (d-2+1/sqrt(e))*A(d) + (e-2+1/sqrt(d))*A(e) - 1/sqrt(de),
# where A(d) = 1/sqrt(d-1)-1/sqrt(d). The final spanning tree T retains
# the original maximum degree q. This lets one pay for more than 4 deletions.

S = 10**15
@lru_cache(None)
def inv(p):
    z = isqrt(S*S // p)
    return F(z, S), F(z + (p*z*z != S*S), S)

def B(d, e):
    dl, dh = inv(d)
    el, eh = inv(e)
    al, ah = inv(d-1)
    bl, bh = inv(e-1)
    wl, wh = inv(d*e)
    return ((d-2+el)*(al-dh) + (e-2+dl)*(bl-eh) - wh,
            (d-2+eh)*(ah-dl) + (e-2+dh)*(bh-el) - wl)

# For diameter D>=3, grow T from a diametral path by successive leaf
# attachments. The parent of an added leaf has at least one neighbor of
# degree >=2: otherwise the current tree is a star, impossible since it
# contains the initial path. Attaching at degree h therefore increases R by
# at least sqrt(h+1)-sqrt(h) + (1-1/sqrt(2))*(1/sqrt(h)-1/sqrt(h+1)).
# This is positive and decreasing in h. Before attachment j (numbered from
# 1), h<=j+1. There are at least q-2 attachments to reach maximum degree q.
# Summing these first q-2 bounds telescopes. With D>=2*rad(G)-1 it gives
# R(T)-rad(G)+1 >= sqrt(q)-1/2+(1-1/sqrt(2))*(1/sqrt(2)-1/sqrt(q)).
# D<=2 instead gives rad(G)=1 and is automatically safe.
def tree_credit(q):
    l, h = inv(q)
    a, b = inv(2)
    return (q*l-F(1,2)+(1-b)*(a-h),
            q*h-F(1,2)+(1-a)*(b-l))

print("q, maximizing degree pair, upper deletion cost / 10^6,"
      " lower tree credit / 10^6, lower residual after 11 / 10^6")
for q in range(3, 9):
    bounds = {(d, e): B(d, e) for d in range(2, q+1)
              for e in range(d, q+1)}
    pair = max(bounds, key=lambda p: bounds[p][0])
    assert all(bounds[p][1] < bounds[pair][0] for p in bounds if p != pair)
    cost = bounds[pair][1]
    credit = tree_credit(q)[0]
    residual = credit - 11*cost
    assert residual > 0
    print(q, pair, ceil(10**6*cost), floor(10**6*credit),
          floor(10**6*residual))

# q>=9: the already certified 2/9 bound and sqrt(q)>=3 suffice.
residual = F(3)-F(1,2)-11*F(2,9)
assert residual == F(1,18)
print("q>=9: residual at least", residual)
print("q<=2: a path or a cycle. Thus cycle rank <=11 is excluded.")

# Locate an actual limitation of this budget, not a graph counterexample.
q = 5
slack12 = tree_credit(q)[1] - 12*B(q,q)[0]
assert slack12 < 0
print("q=5: the same budget at rank 12 has residual strictly below",
      F(ceil(10**6*slack12), 10**6))
```
