```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd

# Test the surplus for EVERY cyclic order with |G\B|=4. Use the
# turn-2 identity max surplus = 2^b * (alpha - 16). For holes, a
# translate of C=G\B must contain each pair's union. Translate a
# nonempty hole's point to 0: every candidate hole now lies in some
# C-c, c in C. There are at most 64 candidate holes, even at huge n.
#
# All incidences needed by this anchored computation are determined
# by equalities of three-term sums in C. Points have form c_i-c_j;
# windows through them have shifts c_i-c_j-c_k. Comparing two such
# shifts needs just a three-term sum equality. Shorter equalities can
# be padded with zero. Thus one instance per three-sum pattern suffices.

trip = list(combinations_with_replacement(range(4), 3))
coeff = [tuple(t.count(i) for i in (1, 2, 3)) for t in trip]
perms = [[trip.index(tuple(sorted(p[i] for i in t))) for t in trip]
         for p in permutations(range(4))]

def orient(v):
    return v if next(x for x in v if x) > 0 else tuple(-x for x in v)

def primitive(v):
    g = gcd(*v)
    return orient(tuple(x//g for x in v))

def dot(v, w):
    return sum(a*b for a, b in zip(v, w))

def cross(v, w):
    a,b,c = v
    x,y,z = w
    return (b*z-c*y, c*x-a*z, a*y-b*x)

R = sorted({orient(tuple(x-y for x,y in zip(v,w)))
            for v,w in combinations(coeff, 2)})
lines = {(primitive(r), gcd(*r)) for r in R}
planes = set()
det_bound = 0
for r, s in combinations(R, 2):
    v = cross(r, s)
    g = gcd(*v)
    if g:
        planes.add((primitive(v), g))
        det_bound = max(det_bound, max(abs(dot(v, u)) for u in R))

def shape(vals):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in vals)

def bits(p):
    while p:
        q = p & -p
        yield q.bit_length()-1
        p ^= q

def anchored(n, C):
    windows = [tuple((x-c) % n for x in C) for c in C]
    holes = {tuple(sorted(h)) for W in windows for k in range(5)
             for h in combinations(W, k)}
    pt = {x: sum(1 << ((x-c) % n) for c in C) for W in windows for x in W}
    def witnesses(h):
        m = (1 << n)-1
        for x in h:
            m &= pt[x]
        return m
    weights = Counter(witnesses(h) for h in holes)
    assert 0 not in weights and all(sum(k for m,k in weights.items()
               if m & (1 << ((-c) % n))) == 16 for c in C)
    # This restriction retains the FULL weight of each surviving mask:
    # compatibility with the anchor depends only on the witness mask.
    # Any clique containing a singleton mask is bounded by the star.
    masks = [m for m in weights if m.bit_count() >= 2]
    w = [weights[m] for m in masks]
    bad = [sum(1 << j for j,y in enumerate(masks) if not x & y) for x in masks]

    @lru_cache(None)
    def opt(p):
        if not p:
            return 0
        v = max(bits(p), key=lambda i: (p & bad[i]).bit_count())
        if not p & bad[v]:
            return sum(w[i] for i in bits(p))
        rest = p ^ (1 << v)
        return max(opt(rest), w[v] + opt(rest & ~bad[v]))

    p = (1 << len(masks))-1
    val = opt(p)
    if val > 16:
        chosen = []
        while p:
            v = (p & -p).bit_length()-1
            rest = p ^ (1 << v)
            if opt(p) == w[v] + opt(rest & ~bad[v]):
                chosen.append(masks[v])
                p = rest & ~bad[v]
            else:
                p = rest
        # Independently enumerate all holes of nonzero mask; account
        # exactly for all remaining base subsets at mask zero.
        global_h = {}
        for t in range(n):
            W = [(x+t) % n for x in C]
            for k in range(5):
                for h in combinations(W, k):
                    h = tuple(sorted(h))
                    global_h[h] = global_h.get(h, 0) | (1 << t)
        ww = Counter(global_h.values())
        ww[0] = (1 << n)-len(global_h)
        if n <= 23:
            Bmask = ((1 << n)-1) ^ sum(1 << x for x in C)
            shifts = [((Bmask << t) & ((1 << n)-1)) | (Bmask >> (n-t))
                      for t in range(n)]
            assert ww == Counter(sum(1 << t for t,W in enumerate(shifts)
                                     if S & W == W) for S in range(1 << n))
        count = sum(ww[x] for x in chosen)
        charge = sum(k for m,k in ww.items() if any(not m & y for y in chosen))
        assert count == val and all(x & y for x in chosen for y in chosen)
        gain = ((1 << (n-4))-1)*count-charge
        assert gain > 0
        print("WIN n C selected_masks I N gain", n,C,chosen,count,charge,gain,flush=True)
        raise SystemExit
    return val

seen = set()
types = Counter()
secondary = Counter()
def test(n, x, source):
    C = (0,) + tuple(a % n for a in x)
    if len(set(C)) != 4:
        return
    vals = [(C[i]+C[j]+C[k]) % n for i,j,k in trip]
    key = shape(vals)
    if key in seen:
        return
    for p in perms:
        seen.add(shape(vals[i] for i in p))
    score = anchored(n, C)
    types[source] += 1
    secondary[score] += 1

# Let W be the rational span of the vanishing relation vectors r in R
# at x=(c1,c2,c3) mod n, normalized by c0=0. If rank(W)=3, after
# dividing out gcd(n,c1,c2,c3), n divides a nonzero 3x3 determinant.
# Dividing out is harmless: every nonempty hole in an anchored family
# is in the subgroup generated by the differences.
for n in range(4, det_bound+1):
    for x in combinations(range(1,n), 3):
        if gcd(n,*x) == 1:
            test(n, x, "bounded_order")
print("relations determinants_max lines planes", len(R),det_bound,len(lines),len(planes),
      "bounded_order_types", sum(types.values()), flush=True)

P = 211
assert det_bound < P and len(R) < P
test(P, (1,4,16), "generic")

# At rank 1 take a vanishing r=g*h with h primitive. The restriction
# of q -> q.x/n mod 1 to Z*h has exponent dividing g. At rank 2 use
# vanishing r,s, primitive plane normal h and g=gcd(r cross s).
# The lattice generated by r,s has index g in its saturation, so the
# same exponent bound holds there. A saturated sublattice is a direct
# summand; every such restriction is represented by some a mod g.
# Add an independent mod-P component d killing W and no relation
# outside W. Then p*a+g*d mod p*g realizes the original pattern.
def offsets(h, g, d, source):
    assert gcd(P,g) == 1
    for a in product(range(g), repeat=3):
        test(P*g, tuple(P*u+g*v for u,v in zip(a,d)), source)

for h,g in sorted(lines):
    j = next(i for i in range(3) if h[i])
    i,k = [u for u in range(3) if u != j]
    outs = [r for r in R if primitive(r) != h]
    for t in range(P):
        d = [0]*3
        d[i],d[k] = 1,t
        d[j] = -(h[i]+t*h[k])*pow(h[j],-1,P) % P
        if all(dot(r,d) % P for r in outs):
            break
    else:
        raise AssertionError("no separating vector")
    assert dot(h,d) % P == 0
    offsets(h,g,d,"line")

for h,g in sorted(planes):
    assert all(dot(h,r) == 0 or dot(h,r) % P for r in R)
    offsets(h,g,h,"plane")

print("all_orders_complement_size_4: unlabeled_three_sum_types",sum(types.values()),
      "first_seen",sorted(types.items()),"labeled_patterns",len(seen),
      "representative_singleton_free_anchored_scores",sorted(secondary.items()),
      "maximum_surplus=0", flush=True)
```
