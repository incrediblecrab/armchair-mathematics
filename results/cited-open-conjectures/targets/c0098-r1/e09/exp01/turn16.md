```python
from itertools import combinations, permutations, product
from collections import Counter

p = 37
F = frozenset(range(1, p))
pairs = ((0, 1), (0, 2), (1, 2))
V = ((1, 0), (0, 1), (-1, -1))

def cosets(q):
    return [frozenset(pow(2, e, p) for e in range(s, 36, 36//q))
            for s in range(36//q)]

def dilate(A, t):
    return frozenset(t*a % p for a in A)

def external(H):
    out = set()
    for i, j in pairs:
        for a, b in product(H[i], H[j]):
            x = (b*V[j][0]-a*V[i][0]) % p
            y = (b*V[j][1]-a*V[i][1]) % p
            z = y*pow(x, -1, p) % p if x else p
            if (a+b) % p == 0:
                assert z in (0, 1, p)
            else:
                assert z not in (0, 1, p)
                out.add(z)
    missing = {t for t in range(1, 36)
               if len(H[0] | dilate(H[1], t) | dilate(H[2], -1-t)) == sum(map(len, H))}
    assert out == {-pow(t, -1, p) % p for t in range(1, 36) if t not in missing}
    return tuple(sorted(out))

# The six 18-element zero-moment supports in turn 14 are the six
# unions of TWO order-nine cosets, not just the two order-18 cosets.
q9, q12 = cosets(9), cosets(12)
q18 = [a | b for a, b in combinations(q9, 2)]
assert len(set(q18)) == 6
for H in (*q9, *q12, *q18):
    assert all(sum(pow(a, j, p) for a in H) % p == 0 for j in range(1, 8))
completed = {}
for size, families in [((9, 9, 18), (q9, q9, q18)), ((12, 12, 12), (q12, q12, q12))]:
    hist = Counter()
    best = 36
    for H in product(*families):
        slopes = external(H)
        hist[len(slopes)] += 1
        if len(slopes) < best:
            best = len(slopes)
            completed[size] = best, H
    print("completion sizes", size, "external histogram", sorted(hist.items()))

actual = Counter()
witnesses = {}
for sizes, (cost, H) in completed.items():
    for a in range(1, 33):
        for b in range(a, (34-a)//2+1):
            n = (a, b, 34-a-b)
            if any(x > s for x, s in zip(n, sizes)):
                continue
            h = tuple(frozenset(sorted(v)[:x]) for v, x in zip(H, n))
            slopes = external(h)
            assert len(slopes) == cost
            if n not in witnesses or cost < len(witnesses[n][1]):
                witnesses[n] = h, slopes

for x in range(3, 13):
    for y in range(x, (36-x)//2+1):
        for z in range(y, 37-x-y):
            D = (x, y, z)
            E = 36-sum(D)
            for n, (h, slopes) in witnesses.items():
                if len(slopes) > E:
                    continue
                actual[D] += sum(all(D[i] != D[j] or a[i] <= a[j] for i, j in pairs)
                                 for a in set(permutations(n)))
assert sum(actual.values()) == 18
print("exact canonical height-profile counts by d", sorted(actual.items()))
for n, (h, s) in sorted(witnesses.items()):
    print("populations", n, "minimum external", len(s))
for n in ((7,9,18), (10,12,12)):
    h, s = witnesses[n]
    print("actual quotient witness", n, "heights", tuple(tuple(sorted(a)) for a in h),
          "normalized external slopes", s)

H = tuple(frozenset(pow(2, shift+3*j, 37) for j in range(n))
          for n, shift in ((10,0),(12,0),(12,2)))
print("simple exponent-form witness: external slopes", external(H))
assert len(external(H)) == 25
```
