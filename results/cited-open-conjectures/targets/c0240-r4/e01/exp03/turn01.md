```python
from itertools import combinations, permutations
from math import comb, gcd
from functools import reduce
from operator import and_

def mask(points):
    return sum(1 << x for x in points)

def points(m):
    return tuple(i for i in range(m.bit_length()) if m >> i & 1)

def rot(m, a, n):
    return ((m << a) & ((1 << n) - 1)) | (m >> (n - a))

def subset_unions(gens):
    u = [0]
    for g in gens:
        u += [x | g for x in u]
    return u

seed = ((0,1,2), (0,3,4), (0,5,6), (1,3,5), (1,4,6), (2,3,6), (2,4,5))
systems = sorted({
    tuple(sorted(mask(p[i] for i in line) for line in seed))
    for p in permutations(range(7))
})
assert len(systems) == 30
recipes = []
for lines in systems:
    assert all((l & m).bit_count() == 1 for l, m in combinations(lines, 2))
    u = subset_unions(lines)
    recipes.append((lines, tuple(
        tuple(u[j] for j in range(1, 128) if j.bit_count() == k)
        for k in range(1, 8)
    )))

def orbit(m, n):
    out = set()
    for d in range(1, n):
        if gcd(d, n) == 1:
            v = mask((d*x) % n for x in points(m))
            out.update(rot(v, a, n) for a in range(n))
    return out

def ie(counts, rows):
    terms = tuple(sum(map(counts.__getitem__, row)) for row in rows)
    return sum(terms[::2]) - sum(terms[1::2]), terms

def certificate(n, B, A, lines, terms, count):
    labelled = tuple(tuple(A[i] for i in points(l)) for l in lines)
    gens = tuple(mask({(x+a) % n for x in points(B) for a in line})
                 for line in labelled)
    assert all(set(l) & set(m) for l, m in combinations(labelled, 2))
    direct = sum(any((s & g) == g for g in gens) for s in range(1 << n))
    assert count == direct
    core = reduce(and_, gens)
    common = tuple(a for a in range(n) if (rot(B, a, n) & core) == rot(B, a, n))
    print(dict(n=n, B=points(B), lines=labelled, IE_by_order=terms,
               union=count, bound=1 << (n-B.bit_count()), common_shifts=common))

# Positive control for equality without a common translate.
A = tuple(range(0, 14, 2))
B = mask((*A, 1))
lines, rows = recipes[0]
counts = [1 << (14-u.bit_count()) for u in subset_unions([rot(B,a,14) for a in A])]
value, terms = ie(counts, rows)
assert value == 64
print("Equality control:")
certificate(14, B, A, lines, terms, value)

for n in (14, 17, 19):
    for b in range(4, 8):
        bound = 1 << (n-b)
        seen = orbit((1 << b)-1, n)  # Exclude exactly the affine interval orbit.
        reps = tested = passed = ties = wins = nonprincipal_ties = max_sum = 0
        best = {}  # One strongest survivor each with and without a common translate.
        for B in range(1 << n):  # First unseen mask is its orbit's minimum integer mask.
            if B.bit_count() != b or B in seen:
                continue
            seen.update(orbit(B, n))
            reps += 1
            shifts = [rot(B, a, n) for a in range(n)]
            top = sorted(range(1, n), key=lambda a: (-(B & shifts[a]).bit_count(), a))[:8]
            for six in combinations(top, 6):
                A = (0, *sorted(six))
                u = subset_unions([shifts[a] for a in A])
                counts = [1 << (n-g.bit_count()) for g in u]
                for lines, rows in recipes:
                    tested += 1
                    raw = sum(map(counts.__getitem__, lines))
                    max_sum = max(max_sum, raw)
                    if raw <= bound:
                        continue
                    passed += 1
                    value, terms = ie(counts, rows)
                    core = reduce(and_, (u[l] for l in lines))
                    common = any((core & t) == t for t in shifts)
                    ties += (value == bound)
                    wins += (value > bound)
                    nonprincipal_ties += (value == bound and not common)
                    if common not in best or value > best[common][0]:
                        best[common] = (value, B, A, lines, terms)
        assert len(seen) == comb(n, b) and tested == reps * 28 * 30
        print(dict(n=n, b=b, reps=reps, tested=tested, bound=bound,
                   max_filter_sum=max_sum, passed=passed, ties=ties,
                   ties_without_common=nonprincipal_ties, wins=wins), flush=True)
        for common, (value, B, A, lines, terms) in sorted(best.items()):
            certificate(n, B, A, lines, terms, value)
```
