```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from bisect import bisect_left
from math import comb

# Three-rank switch on m ordered pairs. On rank m-1 take score <= a;
# on rank m+1 take score >= b. Reject comparable outer layers, then
# take EVERY rank-m set incomparable with the selected outer layers.
# Sweep all real additive pair scores, not just small integer weights.
def experiment(m):
    H = [(m-l-r-f, l, r, f) for f in range(m+1)
         for l in range(m-f+1) for r in range(m-f-l+1)]
    idx = {h:i for i,h in enumerate(H)}
    bit = [1 << i for i in range(len(H))]
    rank = [l+r+2*f for e,l,r,f in H]
    wt = [comb(m,e)*comb(m-e,l)*comb(m-e-l,r) for e,l,r,f in H]
    levels = [[i for i,k in enumerate(rank) if k == j] for j in range(2*m+1)]
    assert all(sum(wt[i] for i in ids) == comb(2*m,k)
               for k,ids in enumerate(levels))
    lo, mid, hi = levels[m-1:m+2]
    middle = sum(bit[i] for i in mid)

    up = [[] for _ in H]
    down = [[] for _ in H]
    for i,h in enumerate(H):
        for x,y in ((0,1),(0,2),(1,3),(2,3)):
            if h[x]:
                g = list(h)
                g[x] -= 1
                g[y] += 1
                j = idx[tuple(g)]
                up[i].append(j)
                down[j].append(i)
    upper = {i:sum(bit[j] for j in up[i]) for i in lo}
    upper2 = {i:sum(bit[j] for j in {k for v in up[i] for k in up[v]})
              for i in lo}
    lower = {i:sum(bit[j] for j in down[i]) for i in hi}

    @lru_cache(maxsize=32768)
    def weight(mask):
        if not mask:
            return 0
        v = mask & -mask
        return wt[v.bit_length()-1] + weight(mask ^ v)

    # Exact completion relation for the nine partial words:
    # 00,10,01,11,0*,1*,*0,*1,**. Split a wildcard and union its
    # two possibilities. Terminal bits are precisely the feasible demands.
    @lru_cache(None)
    def ext(e,l,r,f,A,B,C,D,U):
        if U:
            return (ext(e,l,r,f,A,B,C+1,D,U-1) |
                    ext(e,l,r,f,A,B,C,D+1,U-1))
        if A:
            return ext(e+1,l,r,f,A-1,B,C,D,0) | ext(e,l,r+1,f,A-1,B,C,D,0)
        if B:
            return ext(e,l+1,r,f,0,B-1,C,D,0) | ext(e,l,r,f+1,0,B-1,C,D,0)
        if C:
            return ext(e+1,l,r,f,0,0,C-1,D,0) | ext(e,l+1,r,f,0,0,C-1,D,0)
        if D:
            return ext(e,l,r+1,f,0,0,0,D-1,0) | ext(e,l,r,f+1,0,0,0,D-1,0)
        return bit[idx[e,l,r,f]]

    @lru_cache(None)
    def shapes(k):
        out = [(B,L,k-2*B-L) for B in range(k//2+1)
               for L in range(k-2*B+1) if k-B <= m]
        return sorted(out, key=lambda x:(x[0],abs(x[1]-x[2]),x[1]))

    @lru_cache(None)
    def refinements(B,L,R):
        out = []
        total = 0
        for e in range(B+1):
            for l in range(B-e+1):
                for r in range(B-e-l+1):
                    f = B-e-l-r
                    for x in range(L+1):
                        for y in range(R+1):
                            v = (e,l,r,f,L-x,x,R-y,y,m-B-L-R)
                            out.append((ext(*v),v))
                            total += (comb(B,e)*comb(B-e,l)*comb(B-e-l,r)
                                      *comb(L,x)*comb(R,y))
        assert total == 2**(2*B+L+R)
        return out

    # At any fixed rank, a linear score on four histogram counts is,
    # up to a rank-dependent constant, p*h01 + q*h11. All threshold
    # cuts persist under a sufficiently small perturbation breaking ties.
    # Sample each open direction interval separated by an ordering change.
    critical = sorted({Fraction(H[i][2]-H[j][2], H[j][3]-H[i][3])
                       for layer in (lo,hi) for i,j in combinations(layer,2)
                       if H[i][3] != H[j][3]})
    slopes = ([critical[0]-1] +
              [Fraction(x.numerator+y.numerator,x.denominator+y.denominator)
               for x,y in zip(critical,critical[1:])] + [critical[-1]+1])
    bounds = [comb(2*m,d) for d in range(m+1)]
    seen = set()
    tested = Counter()
    balanced = Counter()
    hardest = None

    for slope in slopes:
        for sign in (-1,1):
            p,q = sign*slope.denominator, sign*slope.numerator
            score = [p*r+q*f for e,l,r,f in H]
            prefixes = []
            mask = shadow = shadow2 = size = 0
            for i in sorted(lo,key=score.__getitem__):
                mask |= bit[i]
                shadow |= upper[i]
                shadow2 |= upper2[i]
                size += wt[i]
                prefixes.append((mask,shadow,shadow2,size,score[i]))
            high = forbidden = highsize = 0
            for j in sorted(hi,key=score.__getitem__,reverse=True):
                high |= bit[j]
                forbidden |= lower[j]
                highsize += wt[j]
                for low,shadow,shadow2,lowsize,a in prefixes:
                    if shadow2 & high:
                        continue
                    outer = low | high
                    if outer in seen:
                        continue
                    seen.add(outer)
                    center = middle & ~(shadow | forbidden)
                    size = lowsize + highsize + weight(center)
                    d = bisect_left(bounds,size)-1
                    if d < 4:
                        continue
                    assert d < m
                    tested[d] += 1
                    family = outer | center
                    missing = []
                    for shape in shapes(d+1):
                        absent = next((v for mask,v in refinements(*shape)
                                       if not (family & mask)), None)
                        if absent is None:
                            if not missing:
                                balanced[d] += 1
                            record = (len(missing),size-bounds[d],d,p,q,a,
                                      score[j],size,shape,2**(d+1))
                            if hardest is None or record[:2] > hardest[:2]:
                                hardest = record
                            break
                        missing.append((shape,absent))
                    else:
                        print("COUNTEREXAMPLE m,d,p,q,a,b,size,bound:",
                              m,d,p,q,a,score[j],size,bounds[d],flush=True)
                        print("missing nine-word vector for every (both,left,right) shape:",
                              missing,flush=True)
                        return True
    print("m",m,"directions",2*len(slopes),"distinct valid switches",len(seen),
          "size-eligible by largest d",dict(sorted(tested.items())),
          "rejected on first balanced transversal",dict(sorted(balanced.items())),
          "hardest (prior failed shapes,surplus,d,p,q,a,b,size,shattered shape,trace size)",
          hardest,flush=True)
    ext.cache_clear()
    refinements.cache_clear()
    weight.cache_clear()
    return False

for m in range(5,13):
    if experiment(m):
        break
```
