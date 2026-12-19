```python
from itertools import combinations, permutations
from collections import Counter
from math import comb, factorial, perm

# Independently test the slice obstruction using only sets and transpositions.
I = bytes(range(12))
def cycles(*cs):
    p = bytearray(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i-1] = j-1
    return bytes(p)

def table(p):
    return p + bytes(range(12,256))

def inverse(p):
    q = bytearray(12)
    for i,j in enumerate(p):
        q[j] = i
    return bytes(q)

def even(p):
    return sum(x > y for i,x in enumerate(p) for y in p[i+1:]) % 2 == 0

gens = [cycles(tuple(range(1,12))), cycles((3,7,11,8),(4,10,5,6)),
        cycles((1,12),(2,11),(3,6),(4,8),(5,9),(7,10))]
assert all(map(even,gens))
gt = list(map(table,gens))
H, seen = [I], {I}
for h in H:
    for g in gt:
        v = h.translate(g)
        if v not in seen:
            seen.add(v)
            H.append(v)
            assert len(H) <= 95040
normalizer = {h[:5]:table(inverse(h)) for h in H}
assert len(normalizer) == len(H) == perm(12,5)
def canon(p):
    return p.translate(normalizer[p[:5]])

# Find the small H-orbit B on unordered 6-sets.
six = set(combinations(range(12),6))
orbits = []
while six:
    seed = min(six)
    orb = {tuple(sorted(h[i] for i in seed)) for h in H}
    assert orb <= six
    six -= orb
    orbits.append(orb)
B = min(orbits,key=len)
print("group size, six-set orbit sizes, first small-orbit block (one-based):",
      len(H), sorted(map(len,orbits)), tuple(i+1 for i in min(B)))

# Exact forbidden right cosets relative to H: t*u*H, t != u.
T = [cycles((i,j)) for i,j in combinations(range(1,13),2)]
bad = {canon(t.translate(table(u))) for t in T for u in T if t != u}
assert I not in bad
hist = Counter()
for tail in permutations(range(5,12)):
    w = I[:5] + bytes(tail)
    if even(w):
        overlap = sum(tuple(sorted(w[i] for i in b)) in B for b in B)
        kind = "identity" if w == I else "forbidden" if w in bad else "admissible"
        hist[kind,overlap] += 1
assert sum(hist.values()) == factorial(12)//(2*len(H))
assert sum(v for (k,_),v in hist.items() if k=="forbidden") == len(bad)
print("all even cosets (kind, shared blocks, count):",
      sorted((k,d,v) for (k,d),v in hist.items()))

# In a fixed ordered-marker slice, every selected coset gives a copy
# of B on the remaining positions, by taking preimages of its blocks.
# Every pair of selected copies must have an admissible relative coset.
overlaps = {d for k,d in hist if k=="admissible"}
assert len(overlaps) == 1
d, = overlaps
N = 16
# m_D counts copies containing D. For integer m_D, (m_D-2)(m_D-3)>=0.
sum_m = N*len(B)
sum_m_m1 = N*(N-1)*d
certificate = sum_m_m1 - 4*sum_m + 6*comb(12,6)
print("for 16 selected cosets: sum m, sum m(m-1), sum (m-2)(m-3):",
      sum_m, sum_m_m1, certificate)
if certificate < 0:
    slices = perm(16,4)
    need = factorial(14)//len(H)
    print("ordered marker slices, upper bound on selected cosets, required cosets:",
          slices, (N-1)*slices, need)
```
