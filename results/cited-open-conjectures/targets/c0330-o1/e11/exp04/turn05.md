```python
from functools import lru_cache
from itertools import combinations
from math import comb, prod

# Test whether the rank certificate can reject over-threshold D from the
# placements alone. Negative control, NOT a conjecture counterexample:
# G = K_4 joined to q disjoint h-vertex paths already contains the target.
# Require more than ordinary marked compatibility: on EVERY chosen repair
# support there must have been no target before the mark was added.
def test(k, h, q, full_rank=False):
    m = q*h
    edges = {(a,a+1) for a in range(m-1) if a//h == (a+1)//h}
    missing = set(combinations(range(m),2))-edges

    @lru_cache(None)
    def arms(a, length):
        ans = set()
        for d in (-1,1):
            end = a+d*(length-1)
            if 0 <= end < m and end//h == a//h:
                ans.add(tuple(range(a,end+d,d)))
        return tuple(sorted(ans))

    pivots = {}
    count = 0
    for a,b in sorted(missing):
        start = count
        # A path using the mark, oriented a->b, splits uniquely into
        # disjoint original-path arms. Thus this enumerates all canonical
        # marked placements, without assuming different marks use new helpers.
        for t in range(1,k):
            for A in arms(a,t):
                for B in arms(b,k-t):
                    if not set(A).isdisjoint(B):
                        continue
                    p = A[::-1]+B
                    lo,hi = min(p),max(p)
                    if lo//h==hi//h and hi-lo==k-1:
                        continue
                    # The k bottom vertices are NOT an original P_k.
                    # On the s+k support any misplaced universal vertices
                    # can swap with bottom centers, so no old joined target
                    # exists there either.
                    count += 1
                    if full_rank:
                        for x,y in zip(p,p[1:]):
                            e = (min(x,y),max(x,y))
                            if e==(a,b) or e in pivots:
                                continue
                            assert e in edges
                            # Clique complement T is [m]\e. In the basis
                            # of bottom wedges this row is zero everywhere
                            # except coordinate e. Evaluation on the mark
                            # eliminates the marked row and keeps this one.
                            T = set(range(m))-set(e)
                            i,j = e
                            diag = (j-i)*prod((i-z)*(j-z) for z in T)
                            assert diag
                            pivots[e] = diag
        if start==count:
            return False
    if not full_rank:
        return True
    assert set(pivots)==edges
    # More placements, even noncanonical ones, cannot increase this rank:
    # D independent bottom missing wedges already force the upper bound.
    r,D = len(pivots),len(missing)
    assert r+D == comb(m,2)
    ak = 3*2**(k//2-1)-2 if k%2==0 else 2**((k+1)//2)-2
    sat = m-m//ak
    print("k,h,q,s,m,D,r,path_sat,excess_D,local_placements,old_canonical_copies",
          (k,h,q,4,m,D,r,sat,sat-r,count,q*(h-k+1)),flush=True)
    return True

for k in range(6,11):
    ak = 3*2**(k//2-1)-2 if k%2==0 else 2**((k+1)//2)-2
    passing = [h for h in range(k,min(ak,2*k-1)) if test(k,h,2)]
    print("k",k,"a_k",ak,"tested h", (k,min(ak-1,2*k-2)),
          "locally repairable h",passing,flush=True)
    for h in sorted({passing[0],passing[-1]}):
        q = max(2,(ak+h-1)//h)
        assert test(k,h,q,True)
        if k==6:
            assert test(k,h,2*q,True)
```
