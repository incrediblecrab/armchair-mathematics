```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod

def sqrtq(n):
    n = F(n)
    if n < 0:
        return None
    a, b = isqrt(n.numerator), isqrt(n.denominator)
    return F(a, b) if a*a == n.numerator and b*b == n.denominator else None

def add(P, Q, B, C):
    if P is None: return Q
    if Q is None: return P
    x, y = P
    z, w = Q
    if x == z and y == -w: return None
    m = ((3*x*x-2*(B+C)*x+B*C)/(2*y) if x == z else (w-y)/(z-x))
    xx = m*m+B+C-x-z
    return xx, m*(x-xx)-y

# Rebuild the complete seed census and independently test torsion using
# Mazur: with full rational 2-torsion the torsion exponent divides 6 or 8.
groups = defaultdict(list)
for j in range(1,57):
    for k,l in combinations((i for i in range(1,57) if i != j),2):
        if k+l == j: continue
        h = F(k*l,k+l-j)
        d = sqrtq(h*(h-j))
        if d: groups[j,h,d].append((k,l))
seeds = set()
for (j,h,d),pairs in groups.items():
    for a,b in combinations(pairs,2):
        s = tuple(sorted((0,j,*a,*b)))
        assert len(set(s)) == 6
        if gcd(*s) == 1 and s <= tuple(s[-1]-x for x in reversed(s)):
            seeds.add((s,h,d))
candidates = {}
orders = Counter()
for s,h,d in seeds:
    for e in (d,-d):
        r = sorted({((i-h-e)/(i-h+e))**2 for i in s})
        A = prod(h-e-i for i in s)
        assert len(r) == 3 and A*prod(1-i for i in r) == (2*e)**6
        B,C = (A*(x-r[0]) for x in r[1:])
        P = A*(1-r[0]), A*(2*e)**3
        X,Y = P
        assert Y and Y*Y == X*(X-B)*(X-C)
        P2 = add(P,P,B,C)
        P3 = add(P2,P,B,C)
        P4 = add(P2,P2,B,C)
        if add(P3,P3,B,C) is None or add(P4,P4,B,C) is None:
            assert P4 is None and P2 is not None
            assert s not in candidates
            candidates[s] = (h,e)
            orders[4] += 1
        else:
            orders["infinite"] += 1
print("Primitive shapes / pairings / quotients:",len({s for s,h,d in seeds}),len(seeds),sum(orders.values()))
print("Orders at z=1:",dict(orders))
assert len(seeds) == 114 and orders == {4:5,"infinite":223}

# Each row gives the index pairs over X=0,B,C; pole; X(infinity);
# B,C; descent root; and a prime of good reduction.
rows = [
    (((2,9),(0,10),(27,34)),30,-50,-1,-2500,0,11),
    (((0,35),(3,30),(5,27)),15,6,-4,-9,0,7),
    (((10,15),(0,18),(25,42)),30,-6,-1,-36,0,11),
    (((0,16),(17,50),(18,25)),20,9,17,81,17,5),
    (((18,25),(0,26),(27,50)),30,-2,-1,-4,0,5),
]
def squareclasses(n):
    ds = [1]
    n = abs(n)
    p = 2
    while p*p <= n:
        if n%p == 0:
            ds += [p*x for x in ds]
            while n%p == 0: n //= p
        p += 1
    if n > 1: ds += [n*x for x in ds]
    return set(ds)|{-x for x in ds}

def image_bound(a,b,mods):
    keep = set()
    for d in squareclasses(b):
        f = b//d
        if d < 0 and f < 0 and (a <= 0 or a*a < 4*b): continue
        for m in mods:
            qr = {x*x%m for x in range(m)}
            # d U^4+a U²V²+f V^4 must be square. In a primitive
            # pair one coordinate is a unit modulo the prime power m.
            if not any((c*x**4+a*x*x+e)%m in qr
                       for c,e in ((d,f),(f,d)) for x in range(m)):
                break
        else:
            keep.add(d)
    return sorted(keep)

def solve(a,b,c):
    a,b,c = map(F,(a,b,c))
    if not a:
        assert b
        return {-c/b}
    v = sqrtq(b*b-4*a*c)
    return set() if v is None else {(-b+v)/(2*a),(-b-v)/(2*a)}

placements = set()
seen = set()
for pairs,pole,K,B,C,r,p in rows:
    seed = tuple(sorted(x for pair in pairs for x in pair))
    h,e = candidates[seed]
    assert pole == h-e
    seen.add(seed)
    i,j = pairs[0]
    for root,(v,w) in zip((0,B,C),pairs):
        # X=K(t-i)(t-j)/(t-pole)^2; verify its three factorizations.
        assert -K*(i+j)+2*root*pole == -(K-root)*(v+w)
        assert K*i*j-root*pole**2 == (K-root)*v*w
    y = sqrtq(K*(K-B)*(K-C))
    assert y is not None and y > 0
    u,v = [z for z in (0,B,C) if z != r]
    a,b = 2*r-u-v,(r-u)*(r-v)
    mods = (3,5,17,64)
    for size in range(len(mods)+1):
        for chosen in combinations(mods,size):
            I = image_bound(a,b,chosen)
            J = image_bound(-2*a,a*a-4*b,chosen)
            if len(I)*len(J) == 4: break
        else: continue
        break
    assert len(I)*len(J) == 4  # 2-isogeny rank formula
    qr = {k*k%p for k in range(p)}
    assert B*C*(B-C)%p
    count = 1+sum(sum(1 for v in range(p) if v*v%p == x*(x-B)*(x-C)%p)
                  for x in range(p))
    assert count == 8
    two = [None]+[(F(z),F(0)) for z in (0,B,C)]
    tors = set(two+[add((F(K),y),Q,B,C) for Q in two])
    assert len(tors) == count
    xs = sorted({P[0] for P in tors if P is not None})
    ts = {F(pole)}
    for x in xs:
        ts |= solve(K-x,-K*(i+j)+2*x*pole,K*i*j-x*pole*pole)
    assert ts == set(seed)|{h,F(pole)}
    one_sign_failures = []
    for t in sorted(ts):
        vals = [t.denominator*n-t.numerator for n in seed]
        c = next(v for v in vals if v)
        products = [c*v for v in vals]
        assert any(sqrtq(v) is None for v in products)
        if min(products) >= 0:
            one_sign_failures.append((str(t),next(v for v in products if sqrtq(v) is None)))
    here = {tuple(left+g*n for n in oriented)
            for oriented in (seed,tuple(seed[-1]-n for n in reversed(seed)))
            for g in range(1,56//seed[-1]+1) for left in range(57-g*seed[-1])}
    assert not placements&here
    placements |= here
    print(seed,"(a,b)",(a,b),"moduli",chosen,"image bounds",I,J,
          "(p,#E)",(p,count),"torsion x",list(map(str,xs)),
          "extra t (center,pole)",(str(h),pole),
          "same-sign failures (t,nonsquare)",one_sign_failures,
          "placements",len(here))

assert seen == candidates.keys()
assert len(placements) == 148
bench = [i for i in range(58) if sqrtq(1+24*i) is not None]
assert bench[-1] == 57 and len(bench[:-1]) == 12
print("Distinct impossible six-index placements:",len(placements))
print("Benchmark indices at N=57:",bench[:-1],"next index:",bench[-1])
```
