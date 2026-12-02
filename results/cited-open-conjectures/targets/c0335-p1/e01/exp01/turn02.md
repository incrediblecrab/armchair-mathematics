```python
from fractions import Fraction as Q
from functools import lru_cache
from collections import Counter
import sympy as sp

# Check two exchange identities for the variational form of the same residual F.
z, x, y = sp.symbols("z x y", positive=True)
leaf = -2*x + 2*y - z*y**2 - (x-y)**2
print("optimized contribution of one added leaf:",
      sp.factor(leaf.subs(y, (1+x)/(1+z)) - (1-z*(1+x)**2/(1+z))))
u, v, r, s = sp.symbols("u v r s")
crossed = (u-s)**2 + (v-r)**2
sorted_cost = (u-r)**2 + (v-s)**2
print("crossed minus sorted edge cost:", sp.factor(crossed-sorted_cost))

def evaluator(b, h, total, R):
    z = 2 / R
    L = b**(h+1)
    n = 2*((L-1)//(b-1)) + total

    @lru_cache(None)
    def half(k, t):
        if k == 0:
            w = t/(z+1)
            return z+t+1-w, 1-t+w, w
        cap = b**k
        q, r = divmod(t, cap)
        p, g, e = z+b+1, 1-b, 0
        for m, j in ((q, cap), (int(r != 0), r), (b-q-int(r != 0), 0)):
            if m:
                P, G, E = half(k-1, j)
                w = m/P
                p -= w
                g += w*G
                e += m*E + w*G**2
        return p, g, e

    def residual(t):
        p, g, e = half(h, t)
        P, G, E = half(h, total-t)
        return e+E + (P*g*g + 2*g*G + p*G*G)/(p*P-1) - (n-1)
    return residual

def sweep(b, h):
    L = b**(h+1)
    counts = Counter()
    for total in range(L, 2*L-1):
        todo = [a for a in range(b, L, b) if 0 < total-a < L
                and not (a > total-a and (total-a) % b == 0)]
        if not todo:
            continue
        n = 2*((L-1)//(b-1))+total
        lo, hi = Q(0), Q((2*h+3)*(n-1)+1)

        def refine():
            nonlocal lo, hi
            mid = (lo+hi)/2
            fc = evaluator(b, h, total, mid)(L)
            if fc > 0:
                hi = mid
            elif fc < 0:
                lo = mid
            else:
                lo, hi = (lo+mid)/2, (mid+hi)/2

        while hi-lo > Q(1,128):
            refine()
        for _ in range(80):
            upper = evaluator(b, h, total, hi)
            assert upper(L) > 0
            remaining = []
            for a in todo:
                if upper(a) < 0:
                    counts["C smaller"] += 1
                else:
                    remaining.append(a)
            if not remaining:
                break
            lower = evaluator(b, h, total, lo)
            assert lower(L) < 0
            todo = []
            for a in remaining:
                ft = lower(a)
                if ft > 0:
                    print("COUNTEREXAMPLE:", (b,h,a,total-a), "n", n,
                          "z", 2/lo, "FT", ft, "FC", lower(L), flush=True)
                    counts["T smaller"] += 1
                else:
                    todo.append(a)
            if not todo:
                break
            refine()
        else:
            counts["unresolved"] += len(todo)
    return counts

grand = Counter()
for b in range(2, 12):
    h = 1
    while b**(h+1) <= 128:
        counts = sweep(b,h)
        print("b,h,L", (b,h,b**(h+1)), dict(counts), flush=True)
        grand.update(counts)
        h += 1
print("All admissible splits up to exchanging halves, L <= 128:", dict(grand))
```
