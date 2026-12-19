```python
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
import sympy as s

# Test the stronger conclusion suggested by the reduction: s-(G) >= 2*t+1.
# Its only remaining core orders are 2 and 3. Check ALL labeled cross
# matrices, without using the gap screen, edge-count screen, or R.
x = s.symbols("x")
eps = s.Rational(1, 10**12)

@lru_cache(None)
def bounds(coeff):
    roots = s.Poly.from_list(coeff, gens=x).intervals(eps=eps)
    assert sum(m for _,m in roots) == len(coeff)-1
    lo = sum(m*min(b,0)**2 for (a,b),m in roots)
    hi = sum(m*min(a,0)**2 for (a,b),m in roots)
    return roots[-1][0], (lo,hi)

for k in (2,3):
    K = s.ones(k)-s.eye(k)
    counts = Counter()
    equal = []
    min_strict = None
    for mask in range(1,1 << (k*k)):
        C = s.Matrix(k,k,lambda i,j:(mask >> (i*k+j)) & 1)
        A = K.row_join(C).col_join(C.T.row_join(K))
        P = A.charpoly(x)
        _,(lo,hi) = bounds(tuple(P.all_coeffs()))
        # Bipartite symmetry gives exact square energy even for irrational roots.
        if P.as_expr().subs(x,-x).expand() == P.as_expr():
            lo = hi = s.trace(A*A)/2
        if lo > 2*k-1:
            counts["strict"] += 1
            q = int(s.floor(10**6*(lo-(2*k-1))))
            min_strict = q if min_strict is None else min(q,min_strict)
        elif lo == hi == 2*k-1:
            counts["equality"] += 1
            equal.append(mask)
        else:
            raise AssertionError((k,mask,P.as_expr(),lo,hi))
    print("equal cores k =",k,"all nonzero labeled cross matrices:",dict(counts),
          "equality masks:",equal,"strict excess lower bound in millionths:",min_strict)

# Independent finite sign-component table. For each k, form literal adjacency
# matrices, rather than equitable quotients. The at-most-two outsiders are
# adjacent if there are two. A mask labels each core vertex by which outsiders
# it meets. Ignore disconnected extensions and ones already containing K_{k+1}.
for k in range(3,7):
    counts = Counter()
    margin = None
    exceptions = []
    for r in (1,2):
        for masks in combinations_with_replacement(range(1 << r),k):
            if r == 2 and masks.count(1) > masks.count(2):
                continue
            d = [sum((m >> j)&1 for m in masks) for j in range(r)]
            if max(d) in (0,k):
                continue
            A = s.diag(s.ones(k)-s.eye(k),s.ones(r)-s.eye(r))
            for i,m in enumerate(masks):
                for j in range(r):
                    A[i,k+j] = A[k+j,i] = (m >> j)&1
            P = A.charpoly(x)
            (a,b),(lo,hi) = bounds(tuple(P.all_coeffs()))
            if a >= k:
                counts["rho >= k"] += 1
            elif lo >= b+1:
                counts["s- >= rho+1"] += 1
                q = int(s.floor(10**6*(lo-b-1)))
                margin = q if margin is None else min(q,margin)
            else:
                assert b < k and hi < a+1
                exceptions.append((r,masks,s.factor(P.as_expr())))
    print("sign clique k =",k,dict(counts),"minimum certified energy rejection margin",
          margin,"millionths; exceptions:",exceptions)
```
