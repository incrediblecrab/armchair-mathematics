```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb, isqrt

V = [(i,j,1) for i in (-1,0,1) for j in (-1,0,1)] + [
    (1,0,0),(0,1,0),(1,1,0),(1,-1,0),(2,1,0),(2,-1,0)]
L = len(V)
ALL = (1 << L) - 1
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def cross(x,y):
    a,b,c = x
    d,e,f = y
    return (b*f-c*e,c*d-a*f,a*e-b*d)
def ids(s):
    return [i for i in range(L) if s >> i & 1]

# Rank-two flats and a ray on each corresponding line of intersection.
rays = {}
for p,q in combinations(V,2):
    v = cross(p,q)
    assert any(v)
    F = sum(1 << i for i,h in enumerate(V) if dot(v,h) == 0)
    rays[F] = v

# Every spherical chamber has a vertex and an edge at that vertex.
# Sample its sign vector at v + eps*s*(v cross h) + eps^2*d*h,
# using lexicographic signs rather than a numerical eps.
topes = set()
for F,v in rays.items():
    for j in ids(F):
        h = V[j]
        u = cross(v,h)
        for s in (-1,1):
            for d in (-1,1):
                T = 0
                for i,g in enumerate(V):
                    value = dot(v,g) or s*dot(u,g) or d*dot(h,g)
                    assert value
                    T |= (value > 0) << i
                topes.update((T, ALL ^ T))
assert len(topes) == 2 + 2*sum(f.bit_count()-1 for f in rays)

def nice_partitions(S,E,flats,a,b):
    # Independence forces each flat through E to be monochrome off E.
    reds = [0]
    for f in flats:
        if f & E:
            g = f ^ E
            reds += [r|g for r in reds if r.bit_count()+g.bit_count() <= a]
    # Off E exactly one occurrence of at least one of the two colors is needed.
    tests = sorted((f.bit_count()-1,f) for f in flats if not f & E)
    for r in reds:
        if r.bit_count() != a:
            continue
        blue = S ^ E ^ r
        if a == b and r > blue:
            continue
        if all((r & f).bit_count() in (1,other) for other,f in tests):
            yield r,blue

def U_hist(B,side,m):
    counts = [0]*(m+1)
    for C in side:
        counts[(B^C).bit_count()] += 1
    return tuple(counts)

# Integer evaluation is injective for the polynomials compared: every
# coefficient is at most the total number of glued chambers, < 2^20.
SHIFT = 20
t = 1 << SHIFT
def encode(coeffs):
    return sum(c << (SHIFT*i) for i,c in enumerate(coeffs))

def product_test(hist,Q,k):
    assert 2*sum(Q)**k < t
    codes = [(encode(h),encode(h[::-1])) for h in sorted(hist)]
    target = (1+t)*encode(Q)**k
    matches = 0
    first_difference = Counter()
    for I in combinations_with_replacement(range(len(codes)),k):
        p = rev = 1
        for i in I:
            x,y = codes[i]
            p *= x
            rev *= y
        diff = (p+t*rev) ^ target
        if diff:
            first_difference[((diff & -diff).bit_length()-1)//SHIFT] += 1
        else:
            matches += 1
    total = comb(len(hist)+k-1,k)
    assert matches + sum(first_difference.values()) == total
    return (matches,total,dict(sorted(first_difference.items())))

print("normal indices:",list(enumerate(V)), "master chambers:",len(topes),flush=True)
first_failure = {}
first_survivor = None
least_matches = None
for n in range(9,13):
    stats = Counter()
    matching_base_counts = Counter()
    for I in combinations(range(L),n):
        S = sum(1 << i for i in I)
        m = n-1
        stats["subsets"] += 1
        flats = [g for f in rays if (g := f&S).bit_count() >= 2]
        assert len(set(flats)) == len(flats)
        b2 = sum(f.bit_count()-1 for f in flats)
        # Necessary by characteristic factorization: b2 = a+b+ab.
        disc = m*m-4*(b2-m)
        if disc < 0 or isqrt(disc)**2 != disc or (m-isqrt(disc))%2:
            continue
        a = (m-isqrt(disc))//2
        b = m-a
        if a < 1:
            continue
        stats["integral_size_subsets"] += 1
        Q = tuple(sum(0 <= j-i <= b for i in range(a+1)) for j in range(m+1))
        seed_topes = None
        for e in I:
            E = 1 << e
            parts = list(nice_partitions(S,E,flats,a,b))
            if not parts:
                continue
            if seed_topes is None:
                stats["nice_subsets"] += 1
                seed_topes = {T&S for T in topes}
                assert len(seed_topes) == 2+2*b2
            stats["nice_pointed_seeds"] += 1
            stats["nice_partitions_with_designated_e"] += len(parts)
            side = sorted(T for T in seed_topes if T&E)
            assert len(side) == sum(Q)
            hist = Counter(U_hist(B,side,m) for B in side)
            full = sum(c for h,c in hist.items()
                       if encode(h)+t*encode(h[::-1]) == (1+t)*encode(Q))
            stats["pointed_with_full_match"] += int(full > 0)
            stats["pointed_with_full_but_not_one_sided_base"] += int(full > hist[Q])
            matching_base_counts[hist[Q]] += 1
            r,blue = parts[0]
            key = (n,I,e,ids(r),ids(blue))
            if hist[Q]:
                stats["pointed_with_Q"] += 1
                if least_matches is None or hist[Q] < least_matches[0]:
                    least_matches = (hist[Q],key,Q,len(side),full,
                                     next(B for B in side if U_hist(B,side,m)==Q))
                continue
            stats["passed_to_gluing"] += 1
            outcome = {k:product_test(hist,Q,k) for k in (2,3)}
            record = (key,Q,full,sorted(hist.items()),outcome,side)
            if first_survivor is None:
                first_survivor = record
            for k,(matches,total,_) in outcome.items():
                if not matches:
                    stats[f"no_glued_match_k{k}"] += 1
                    if k not in first_failure:
                        first_failure[k] = record
                        print("CERTIFICATE k =",k,
                              "(seed, Q, number of full seed matches, U table, "
                              "product tests [matches,total,first differing degree counts], "
                              "positive-side chamber masks):",record,flush=True)
    print("n =",n,dict(stats),"one-sided matching base counts -> pointed seeds:",
          dict(sorted(matching_base_counts.items())),flush=True)
print("fewest positive nonzero one-sided matches (count,seed,Q,side size,full matches,base mask):",
      least_matches)
if first_survivor and not first_failure:
    print("first seed reaching product test:",first_survivor)
print("certified failing copy counts:",sorted(first_failure))
```
