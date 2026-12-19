```python
from collections import Counter
from functools import cache
from math import comb

@cache
def rect_product(s, u, v):
    # Decompose (u^s) times (v^s) in GL(2s) by the LR rule:
    # read a straight tableau of shape (v^s) right-to-left, top-to-bottom,
    # retaining exactly the words whose every prefix added to (u^s) is dominant.
    if u < v:
        return rect_product(s, v, u)
    n = 2*s
    weight = [u]*s + [0]*s
    grid = [[0]*v for _ in range(s)]
    out = Counter()
    def visit(h):
        if h == s*v:
            out[tuple(weight)] += 1
            return
        i, r = divmod(h, v)
        j = v-1-r
        lo = grid[i-1][j]+1 if i else 0
        hi = grid[i][j+1] if r else n-1
        for x in range(lo, min(hi, n-1-(s-1-i))+1):
            if x and weight[x] == weight[x-1]:
                continue
            weight[x] += 1
            grid[i][j] = x
            visit(h+1)
            weight[x] -= 1
    visit(0)
    return out

# At t=m and k=2 the conjugate skew diagram splits into three disjoint
# rectangles, height s=pm, widths q*g_i; the positive g_i sum to five.
# One width is q. Moving that representation across Hom cancels det^q
# in target ((4q)^s,q^s), leaving the product (3q)^s times (q)^s.
for s in range(1,6):
    vals = []
    for q in range(1,6):
        right = rect_product(s, 3*q, q)
        overlaps = []
        for u,v in ((3,1),(2,2)):
            left = rect_product(s, u*q, v*q)
            overlaps.append(sum(a*left[b] for b,a in right.items()))
        # Stable Weyl coefficient after contraction of the one intermediate
        # block: one complementary pair per subpartition of (s^q).
        stable = comb(s+q,s)
        assert overlaps == [stable,stable], (s,q,overlaps,stable)
        vals.append(overlaps[0])
    print("k=2 minimal, both plateau types; s =",s,"q=1..5:",vals,flush=True)

# For k=3, s=1 the minimal plateau widths are (2,1,1,1) in some order.
# Compute the GL(2) coefficient of (4q,q) via the SL(2) rule in the paper.
for q in (1,2,3,5,10,20,50):
    mult = Counter({2*q:1})
    for _ in range(3):
        nxt = Counter()
        for d,w in mult.items():
            for e in range(abs(d-q),d+q+1,2):
                nxt[e] += w
        mult = nxt
    # Stable coefficient: three column heights with sum q.
    stable = sum(q-i+1 for i in range(q+1))
    print("k=3 q =",q,"minimal,stable:",mult[3*q],stable)
    assert mult[3*q] == stable
```
