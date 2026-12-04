```python
from functools import lru_cache
from collections import Counter, defaultdict
from itertools import product, combinations_with_replacement
from math import comb, prod
from fractions import Fraction

# A state records every term width, including any redundant terms left
# by restriction. Store possible diagonal polynomials, not just slopes.
def search(d, B):
    zero = (0,)*(d+1)
    one = (1,)+(0,)*d
    @lru_cache(None)
    def half(q):
        return sum(a << (d-i) for i,a in enumerate(q))
    @lru_cache(None)
    def mass(q):
        return (sum(2*i*a << (d-i) for i,a in enumerate(q))
                + abs(2*half(q)-(1<<d)))
    @lru_cache(None)
    def layers(q,n):
        # Counts, not probabilities, on layers of an n-bit realization.
        return tuple(sum(q[i]*comb(n-i,t-i) for i in range(min(t,d,n)+1))
                     for t in range(n+1))
    @lru_cache(None)
    def choices(w):
        wc = tuple(sorted(Counter(w).items()))
        out = []
        for v in product(*(range(k+1) for _,k in wc)):
            if sum(v)<2: continue
            h = tuple(i for (i,_),j in zip(wc,v) for _ in range(j))
            u = tuple(i for (i,k),j in zip(wc,v) for _ in range(k-j))
            out.append((h,u,tuple(sorted(u+tuple(i-1 for i in h)))))
        return out
    @lru_cache(None)
    def F(w):
        if not w: return (zero,)
        if w[0]==0: return (one,)
        s = sum(w)
        out = set()
        if s<=d:
            q = list(one)
            for k in w:
                for i in range(d,k-1,-1): q[i] -= q[i-k]
            out.add(tuple(a-b for a,b in zip(one,q)))
        k = w[0]
        for h,u,v in choices(w):
            # For actual branches f0 <= f1 their layer counts are ordered.
            # Pad both on the same N bits, an upper bound on the number of
            # coordinates other than the coordinate we split on.
            N = s-len(h)
            plus = defaultdict(list)
            for r in F(v): plus[r[d]].append(r)
            # Conditional on the shared bit being one, loss requires f0
            # to lose and all shortened terms to fail. The decreasing
            # events are positively correlated (Harris).
            scale = 1 << (sum(h)-len(h))
            fail = prod((1<<(a-1))-1 for a in h)
            for q in F(u):
                for r in plus[q[d]]:
                    if ((1<<d)-half(r))*scale < ((1<<d)-half(q))*fail:
                        continue
                    if any(a>b for a,b in zip(layers(q,N),layers(r,N))):
                        continue
                    t = (q[0],)+tuple(q[i]+r[i-1]-q[i-1] for i in range(1,d+1))
                    # In a union of width profile w, the lowest-order
                    # coefficient counts distinct terms of minimum width.
                    if any(t[:k]) or not 1<=t[k]<=w.count(k):
                        continue
                    out.add(t)
        return tuple(out)
    den=1<<d
    for b in range(1,B+1):
        pool=set()
        winwidth=[]
        for w in combinations_with_replacement(range(1,d+1),b):
            ff=F(w)
            pool.update(ff)
            if any(mass(q)**2>d*den**2 for q in ff):
                winwidth.append(w)
        print("D,b",d,b,"diagonals",len(pool),"max lifted mass",
              Fraction(max(map(mass,pool)),den),"loose width states",len(winwidth))
        if winwidth:
            print("  first state and spurious-or-real winner:",
                  winwidth[0],next(q for q in F(winwidth[0]) if mass(q)**2>d*den**2))
for d,b in [(1,8),(3,9),(5,7)]:
    search(d,b)
```
