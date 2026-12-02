```python
from itertools import product, combinations
from fractions import Fraction as Q
from collections import Counter

def test(m):
    blocks = [((1 << n) - 1) << sum(m[:i]) for i, n in enumerate(m)]
    E = sum(blocks)
    flats = [[] for _ in range(9)]
    shape = {}
    for parts in product(*[[0, *[1 << j for j in range(sum(m[:i]), sum(m[:i+1]))], b]
                            for i, b in enumerate(blocks)]):
        r = tuple(min(2, p.bit_count()) for p in parts)
        F = sum(parts)
        flats[sum(r)].append(F)
        shape[F] = tuple(sorted(zip(m, r)))
    def inside(X, Y):
        return X & Y == X

    # Store counts of flags ending at each rank-2 and rank-3 flat.
    n1 = {L: sum(inside(P, L) for P in flats[1]) for L in flats[2]}
    plane = {}
    for T in flats[3]:
        lines = [L for L in flats[2] if inside(L, T)]
        plane[T] = (sum(inside(P, T) for P in flats[1]), len(lines),
                    sum(n1[L] for L in lines))
    def W(J):
        a = sum(inside(P, J) for P in flats[1])
        lines = [L for L in flats[2] if inside(L, J)]
        planes = [v for T, v in plane.items() if inside(T, J)]
        b, c = len(lines), len(planes)
        e12 = sum(n1[L] for L in lines)
        e13, e23, e123 = map(sum, zip(*planes))
        e = e12 + e13 + e23
        return (e123-e+a+b+c-1, e-2*(a+b+c)+3, b-1)

    H = flats[4]
    w = list(map(W, H))
    def subtract_sum(u, vs):
        vs = list(vs)
        return tuple(a-sum(v[i] for v in vs) for i, a in enumerate(u))
    base = tuple(-z for z in subtract_sum(W(E), w))
    children, mask, delta = {}, {}, {}
    for J in flats[5]+flats[6]+flats[7]:
        children[J] = [i for i, F in enumerate(H) if inside(F, J)]
        mask[J] = sum(1 << i for i in children[J])
        delta[J] = subtract_sum(W(J), (w[i] for i in children[J]))

    # Two rank >=6 proposals cannot coexist; verify directly, then branch
    # on the unique such proposal up to permutations preserving block sizes.
    high = flats[6]+flats[7]
    assert all(mask[J] & mask[K] for J, K in combinations(high, 2))
    reps = {shape[J]: J for J in high}
    branches = []
    for anchor in [None, *reps.values()]:
        d = delta[anchor] if anchor is not None else (0, 0, 0)
        fixed = tuple(a+b for a,b in zip(base,d))
        eligible = [J for J in flats[5] if anchor is None or not mask[J] & mask[anchor]]
        branches.append((anchor, fixed, eligible))

    def scaled(v, s):
        p, q = s.numerator, s.denominator
        return q*q*v[0]-p*q*v[1]+p*p*v[2]

    # Integer packing bound. Charge each positive gain uniformly to its
    # rank-4 children, rounding up. A compatible selection uses each child
    # at most once, even after conditioning on the anchor.
    def bounds(s):
        out = []
        for anchor, fixed, eligible in branches:
            price = [0]*len(H)
            for J in eligible:
                gain = scaled(delta[J], s)
                k = len(children[J])
                if gain > 0:
                    u = (gain+k-1)//k
                    for i in children[J]:
                        price[i] = max(price[i], u)
            out.append(scaled(fixed,s)+sum(price))
        return out

    print("seed", m, "rank counts", list(map(len,flats)), "baseline", base,
          "baseline discriminant", base[1]**2-4*base[0]*base[2])
    print("W(E)", W(E), "rank-5 correction types", sorted(Counter(delta[J] for J in flats[5]).items()))
    scores = []
    for s in sorted({Q(p,q) for q in range(1,9) for p in range(1,3*q+1)}):
        u = bounds(s)
        scores.append((s, u))
    good = [(s,u) for s,u in scores if max(u)<0]
    if good:
        s,u = min(good, key=lambda a:(a[0].denominator, a[0].numerator))
        print("common separator -s:", s, "upper bounds on q^2 G(-s):")
        for (J,_,eligible), z in zip(branches,u):
            print("  ", None if J is None else shape[J], "eligible", len(eligible), "bound", z)
    else:
        s,u = min(scores,key=lambda a: Q(max(a[1]),a[0].denominator**2))
        print("best common trial", s, "worst bound", max(u))
        for i,(J,_,eligible) in enumerate(branches):
            t,v = min(scores,key=lambda a: Q(a[1][i],a[0].denominator**2))
            print("  ", None if J is None else shape[J], "eligible",len(eligible),
                  "individual best",t,"scaled bound",v[i])

for m in [(3,3,3,3),(3,3,4,5)]:
    test(m)
```
