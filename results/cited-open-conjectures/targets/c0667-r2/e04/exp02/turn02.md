```python
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import gzip, json

with gzip.open("/tmp/mixed-floor-mcxq73l7/halves.json.gz", "rt") as f:
    hits = {(n,m,d): ss for n,m,d,ss in json.load(f)}

BASE = 1 << 32  # No carries: even a joined tree has at most 23 edges.
S = 1 << 80
D = 1 << 40

def sqpoly(M, h):
    # chi(x) = x^(h mod 2) P(x^2), descending coefficients of P.
    return tuple((-1)**j * ((M >> (32*j)) % BASE) for j in range(h//2+1))

def shifted(P, a, b):
    # Taylor coefficients of b^deg(P) P((X+a)/b), constant first.
    q = [c*b**j for j,c in enumerate(P)]
    while q:
        for j in range(1, len(q)):
            q[j] += a*q[j-1]
        yield q.pop()

def cmp_largest(P, a, b):
    it = shifted(P, a, b)
    c = next(it)
    if c < 0 or any(z < 0 for z in it):
        return 1
    return 0 if c == 0 else -1

def interval(P, l, u):
    # Exact Horner enclosure on [l/S,u/S], with positive endpoints.
    lo = hi = P[0]
    den = 1
    for c in P[1:]:
        den *= S
        lo = lo*(l if lo >= 0 else u) + c*den
        hi = hi*(u if hi >= 0 else l) + c*den
    return Fraction(lo,den), Fraction(hi,den)

@lru_cache(None)
def half(code, m):
    adj, stack = [], []
    for c in code:
        if c == '(':
            v = len(adj)
            adj.append([])
            if stack:
                adj[v].append(stack[-1])
                adj[stack[-1]].append(v)
            stack.append(v)
        else:
            stack.pop()
    assert not stack
    h = len(adj)
    masks = [sum(1 << w for w in ns) for ns in adj]
    full = (1 << h)-1

    @lru_cache(None)
    def matching(mask):
        if not mask:
            return 1
        bit = mask & -mask
        rem = mask ^ bit
        ns = masks[bit.bit_length()-1] & rem
        acc = matching(rem)
        while ns:
            w = ns & -ns
            acc += BASE*matching(rem ^ w)
            ns ^= w
        return acc

    def rooted(v, p):
        return '(' + ''.join(sorted(rooted(w,v) for w in adj[v] if w != p)) + ')'

    orbits = defaultdict(list)
    for v in range(h):
        orbits[rooted(v,-1)].append(v)

    M = matching(full)
    P = sqpoly(M,h)
    if cmp_largest(P,m,1) == 0:
        l = u = m*S
    else:
        l, u = (m-1)*S, (m+1)*S
        while u-l > 1:
            mid = (l+u)//2
            side = cmp_largest(P,mid,S)
            if side > 0:
                l = mid
            elif side < 0:
                u = mid
            else:
                l = u = mid
                break

    # At y=r^2 the adjugate identity is z_v^2 =
    # P_(H-v)(y) / [2 y^(h mod 2) P'_H(y)].
    d = len(P)-1
    denom = [2*(d-i)*P[i] for i in range(d)] + [0]*(h%2)
    dl, du = interval(denom,l,u)
    assert dl > 0
    reps = []
    norm_lo = norm_hi = 0
    for vs in orbits.values():
        a = vs[0]
        F = matching(full ^ (1 << a))
        ql, qu = interval(sqpoly(F,h-1),l,u)
        assert ql > 0
        zl, zu = ql/du, qu/dl
        reps.append((a,F,zl,zu))
        norm_lo += len(vs)*zl
        norm_hi += len(vs)*zu
    assert norm_lo <= 1 <= norm_hi
    matching.cache_clear()
    return M, reps

def above(P, t):
    # Number of adjacency eigenvalues > t/D, t >= 0. Descartes variations
    # are exact with multiplicity because the shifted polynomial is real-rooted.
    signs = [z > 0 for z in shifted(P,t*t,D*D) if z]
    return sum(a != b for a,b in zip(signs,signs[1:]))

@lru_cache(None)
def gapbox(M,n):
    P = sqpoly(M,n)
    assert above(P,0) >= 2 and above(P,5*D) == 0
    def bracket(k):
        lo, hi = 0, 5*D
        while hi-lo > 1:
            mid = (hi+lo)//2
            if above(P,mid) >= k:
                lo = mid
            else:
                hi = mid
        return lo,hi
    a,b = bracket(1)
    c,d = bracket(2)
    return a-d,b-c  # strict bounds on D*g

def sqrt_floor_scaled(q):
    return isqrt((q.numerator*D*D)//q.denominator)

print("n m | pairs_with_equal_upper pairs_with_strict_upper | root_orbit_joins product_discards inertia_tests gap_proved_above_U")
for n in (22,23,24):
    U = Fraction(1,1 << (n-12))
    prodlow = produp = closest_gap = None
    unresolved = []
    for m in range(5,n//2):
        pairs = [0,0]
        joins = discards = tests = losses = 0
        for A in hits.get((n,m,-1),[]):
            for side in (0,1):
                for B in hits.get((n,m,side),[]):
                    if len(A)+len(B) != 2*n:
                        continue
                    pairs[side] += 1
                    MA, ra = half(A,m)
                    MB, rb = half(B,m)
                    for a,FA,al,au in ra:
                        for b,FB,bl,bu in rb:
                            joins += 1
                            pl, pu = al*bl, au*bu
                            if prodlow is None or pl < prodlow:
                                prodlow = pl
                            if produp is None or pu < produp:
                                produp = pu
                                prod_witness = (m,A,a,B,b)
                            if pl >= U*U:
                                discards += 1
                                continue
                            tests += 1
                            gl, gu = gapbox(MA*MB + BASE*FA*FB,n)
                            obj = (m,A,a,B,b)
                            if closest_gap is None or gu < closest_gap[1]:
                                closest_gap = (gl,gu,obj)
                            if gl >= D*U:
                                losses += 1
                            else:
                                unresolved.append((gl,gu,obj))
        print(n,m,"|",*pairs,"|",joins,discards,tests,losses)
    print("order",n,"D*U =",int(D*U),
          "D*minimum coordinate product enclosed by",
          (sqrt_floor_scaled(prodlow),sqrt_floor_scaled(produp)+1),
          "witness for upper bound",prod_witness)
    print("smallest inertia-tested gap, in units 1/D:",closest_gap)
    print("not certified above U:",len(unresolved),unresolved[:5])
print("Object format: (m, lower-half parenthesis code, root index, upper-half code, root index); indices are 0-based preorder.")
```
