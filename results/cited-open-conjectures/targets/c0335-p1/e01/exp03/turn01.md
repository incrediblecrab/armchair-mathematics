```python
from collections import Counter
from fractions import Fraction as R
from functools import cache
from itertools import product
from math import floor
from scipy.optimize import brentq
import sympy as sp

def order(b, h, occ):
    return 1 + (b + 1) * (b**h - 1) // (b - 1) + sum(occ)

# tau_v = 2-deg(v). The tree identities D L = 1 tau^T - 2I and
# D tau = (n-1)1 give 2 D^{-1} = tau tau^T/(n-1) - L.
# Thus F(t) = tau^T (L+2I/t)^{-1} tau - (n-1) is strictly
# increasing for t>0 and has its unique zero at rho(D).
def F(b, h, occ, t):
    shift = 2 / t

    def eliminate(parent_count, children):
        deg = parent_count + sum(m for m, _ in children)
        a, c, energy = deg + shift, 2 - deg, 0
        for m, (inv, rhs, e) in children:
            a -= m * inv
            c += m * rhs
            energy += m * e
        return 1 / a, c / a, energy + c*c/a

    @cache
    def branch(r, k):
        if r == 0:
            return eliminate(1, [])
        if r == 1:
            return eliminate(1, [(k, branch(0, 0))] if k else [])
        cap = b**(r-1)
        full, rem = divmod(k, cap)
        parts = [(full, cap), (int(rem != 0), rem), (b-full-int(rem != 0), 0)]
        return eliminate(1, [(m, branch(r-1, j)) for m, j in parts if m])

    children = [(m, branch(h, k)) for k, m in Counter(occ).items()]
    return eliminate(0, children)[2] - (order(b, h, occ) - 1)

@cache
def box(b, h, occ, scale=10**6):
    n = order(b, h, occ)
    # Floating point only proposes endpoints; every returned bound is exact.
    x = brentq(lambda t: F(b, h, occ, t), 1., float(2*(h+1)*n))
    j = floor(scale*x)
    while F(b, h, occ, R(j, scale)) > 0:
        j -= 1
    while F(b, h, occ, R(j+1, scale)) < 0:
        j += 1
    return R(j, scale), R(j+1, scale)

def direct_seed(occ):
    slots = list(product(range(2), repeat=2))
    V = [()] + [(i,) for i in range(3)] + list(product(range(3), range(2)))
    V += [(i,)+s for i,k in enumerate(occ) for s in slots[:k]]
    def distance(u, v):
        common = 0
        for a,b in zip(u,v):
            if a != b:
                break
            common += 1
        return len(u) + len(v) - 2*common
    D = sp.Matrix([[distance(u,v) for v in V] for u in V])
    p = D.charpoly().as_poly()
    lo, hi = map(sp.Rational, box(2, 2, occ))
    assert p.eval(lo) != 0 and p.eval(hi) != 0
    assert p.count_roots(lo, hi) == 1 and p.count_roots(hi, sp.oo) == 0
    print("seed", occ, "n", len(V), "rho in", (lo, hi),
          "Perron factor", next(f.as_expr() for f,m in p.factor_list()[1]
                                if f.count_roots(lo,hi)))

direct_seed((4,1,0))
direct_seed((3,2,0))

def sweep(b, h):
    B, d = b**h, b+1
    count = single = star = 0
    closest = None
    for k in range(1, d*B):
        C = tuple(min(B, max(0, k-i*B)) for i in range(d))
        targets = {}
        for i,a in enumerate(C):
            for j,c in enumerate(C):
                if i == j:
                    continue
                for ell in range(1, min(a, B-c)+1):
                    v = list(C)
                    v[i] -= ell
                    v[j] += ell
                    T = tuple(sorted(v, reverse=True))
                    if T != C:
                        targets.setdefault(T, set()).add((ell, a%b == c%b == 0))
        for T,moves in sorted(targets.items()):
            for scale in (10**6, 10**9, 10**12):
                cl,ch = box(b,h,C,scale)
                tl,th = box(b,h,T,scale)
                if th < cl:
                    print("COUNTEREXAMPLE", b,h,C,T,"moves",moves,
                          "C interval",cl,ch,"T interval",tl,th)
                    return False
                if ch < tl:
                    break
            else:
                print("UNRESOLVED", b,h,C,T,cl,ch,tl,th)
                return False
            count += 1
            single += any(ell == 1 for ell,_ in moves)
            star += (b,True) in moves
            item = (tl-ch, th-cl, C, T)
            if closest is None or item < closest:
                closest = item
    print("b,h", (b,h), "certified increases", count, "single-leaf", single,
          "aligned whole-star", star, "smallest gap lower bound", str(closest[0]),
          "attaining comparison", closest[2:], "gap upper bound", str(closest[1]),
          flush=True)
    return True

for b,h in [(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)]:
    if not sweep(b,h):
        break
```
