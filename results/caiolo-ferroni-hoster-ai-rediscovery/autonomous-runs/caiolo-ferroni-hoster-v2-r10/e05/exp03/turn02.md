```python
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from collections import Counter

# Certify the same separators on whole boxes of block sizes, not just at
# sampled points. Each free size is >= k+1, so it never changes which
# block unions are saturated. A chain has at most one transition from an
# unsaturated subset to a saturated union. Only that transition has a
# size-dependent multiplicity, of degree <= k in each free size.

@cache
def boolean_flags(h):
    f = [0] * (1 << max(0, h-1))
    f[0] = 1
    for j in range(1, h):
        b = 1 << (j-1)
        for t, v in enumerate(boolean_flags(j)):
            f[b+t] += comb(h,j)*v
    return tuple(f)

@cache
def unsaturated(k, n):
    # (cardinality, excess, number of subsets)
    if not n:
        return ((0,0,1),)
    counts = Counter()
    for j,e,mult in unsaturated(k,n[:-1]):
        for a in range(min(n[-1],k-e)+1):
            counts[j+a,e+max(0,a-1)] += mult*comb(n[-1],a)
    return tuple((j,e,v) for (j,e),v in counts.items())

@cache
def flags(k, n):
    if sum(n)-len(n) < k:
        return boolean_flags(sum(n))
    h = len(n)+k
    f = [0]*(1 << (h-1))
    f[0] = 1
    def add(j,mult,lower):
        b = 1 << (j-1)
        for t,v in enumerate(lower):
            f[b+t] += mult*v
    by_rank = Counter()
    for j,e,v in unsaturated(k,n):
        by_rank[j] += v
    for j,mult in by_rank.items():
        if j:
            add(j,mult,boolean_flags(j))
    for p in range(1,len(n)):
        for sub in combinations(n,p):  # distinct masks, even for equal sizes
            if sum(sub)-p >= k:
                add(p+k,1,flags(k,sub))
    return tuple(f)

@cache
def gamma(k,abc):
    d = k+4
    beta = list(flags(k,tuple(sorted((2,3)+abc))))
    for i in range(d):
        b = 1 << i
        for t in range(1 << d):
            if t & b:
                beta[t] -= beta[t^b]
    g = [0]*(d//2+1)
    for s in range(1 << (d-1)):
        if not s & (s << 1):
            g[s.bit_count()] += beta[(1 << d)-1-s]
    return tuple(g)

probes = {2: ((-1,1),(-1,5)), 3: ((-1,2),(-1,10)),
          4: ((-1,1),(-1,3),(-1,18))}

def targets(k,abc):
    g = gamma(k,tuple(sorted(abc)))
    m = len(g)-1
    return (g[0],g[-1])+tuple(
        (-1)**(m-j)*sum(v*p**i*q**(m-i) for i,v in enumerate(g))
        for j,(p,q) in enumerate(probes[k],1))

for k in (2,3,4):
    boxes = 0
    positive = zero = negative = 0
    minpos = None
    worst = None
    minconstant = None
    for p in range(4):
        for fixed in combinations_with_replacement(range(2,k+1),3-p):
            boxes += 1
            base = k+1
            axes = list(product(range(k+1),repeat=p))
            vals = {u:targets(k,fixed+tuple(base+x for x in u)) for u in axes}
            # Forward differences at zero are the coefficients in the
            # product basis prod_i binom(n_i-(k+1), alpha_i).
            coeff = vals.copy()
            for i in range(p):
                prev = coeff
                coeff = {
                    u:tuple(sum((-1)**(u[i]-j)*comb(u[i],j)
                                *prev[u[:i]+(j,)+u[i+1:]][ell]
                                for j in range(u[i]+1))
                            for ell in range(len(prev[u])))
                    for u in axes}
            c0 = coeff[(0,)*p]
            minconstant = c0 if minconstant is None else tuple(map(min,zip(minconstant,c0)))
            for u,cs in coeff.items():
                for ell,c in enumerate(cs):
                    if c>0:
                        positive += 1
                        minpos = c if minpos is None else min(minpos,c)
                    elif c==0:
                        zero += 1
                    else:
                        negative += 1
                        entry = (c,fixed,p,ell,u)
                        if worst is None or entry < worst:
                            worst = entry
            # Verify each box expansion away from its interpolation nodes.
            y = (17,252,65536)[:p]
            check = tuple(sum(cs[ell]*prod(comb(v,a) for v,a in zip(y,u))
                              for u,cs in coeff.items()) for ell in range(len(c0)))
            assert check == targets(k,fixed+tuple(base+x for x in y))
    print("k, boxes, positive/zero/negative Newton coefficients, minimum positive:",
          k,boxes,(positive,zero,negative),minpos)
    print("minimum box constants (g0, leading, signed cleared probe values):",minconstant)
    if worst is not None:
        print("most negative coefficient (value,fixed,#free,target,multi-index):",worst)
```
