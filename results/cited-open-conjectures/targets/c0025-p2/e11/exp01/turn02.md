```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

rng = Random(224)
g = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
words = [0]
for j in range(12):
    words += [x ^ (g << j) for x in words]
octads = [x | ((x.bit_count() & 1) << 23) for x in words
          if x.bit_count() in (7, 8)]
assert len(octads) == 759
blocks = sorted(frozenset(i for i in range(22) if x >> i & 1)
                for x in octads if x >> 22 == 3)
blocks.sort(key=sorted)
assert len(blocks) == 77
assert set(Counter(t for b in blocks for t in combinations(sorted(b), 3)).values()) == {1}

def incidence(bs):
    return [sum(1 << j for j, b in enumerate(bs) if i in b) for i in range(22)]

src = incidence(blocks)
def design_iso(target):
    dst = incidence(target)
    def extend(i, unused, cells, p):
        if i == 22:
            return p
        candidates = sorted(unused)
        rng.shuffle(candidates)
        splits = [(a & src[i], a & ~src[i], b) for a, b in cells]
        for j in candidates:
            nxt = []
            for a1, a0, b in splits:
                b1 = b & dst[j]
                if a1.bit_count() != b1.bit_count():
                    break
                if a1:
                    nxt.append((a1, b1))
                if a0:
                    nxt.append((a0, b ^ b1))
            else:
                r = extend(i + 1, unused - {j}, nxt, p + [j])
                if r is not None:
                    return r
        return None
    mask = (1 << 77) - 1
    r = extend(0, set(range(22)), [(mask, mask)], [])
    assert r is not None
    assert {frozenset(r[i] for i in b) for b in blocks} == set(target)
    return r

even_gens = []
for _ in range(60):
    p = Permutation(design_iso(blocks))
    if p.signature() == 1 and (not even_gens or not M22.contains(p)):
        even_gens.append(p)
        M22 = PermutationGroup(even_gens)
        if M22.order() == 443520:
            break
assert M22.order() == 443520

M11 = PermutationGroup(Permutation(list(range(1,11)) + [0]),
                       Permutation([[2,6,10,7],[3,9,4,5]], size=11))
assert M11.order() == 7920

def order(p):
    seen = 0
    m = 1
    for i in range(len(p)):
        if not (seen >> i & 1):
            j, k = i, 0
            while not (seen >> j & 1):
                seen |= 1 << j
                j, k = p[j], k + 1
            m = lcm(m, k)
    return m

mcl_mass = {2:Fraction(1,40320), 6:Fraction(11,360), 9:Fraction(2,27),
            10:Fraction(1,30), 11:Fraction(2,11), 14:Fraction(1,7),
            30:Fraction(1,15)}
for name, H in [('M22', M22), ('M11', M11)]:
    hist = Counter(order(p) for p in H.generate_schreier_sims(af=True))
    assert sum(hist.values()) == H.order()
    absent = sorted(mcl_mass.keys() - hist.keys())
    b = sum(mcl_mass[k] for k in absent)
    print("McL /", name, "H order histogram", sorted(hist.items()),
          "forced omitted orders", absent, "delta >=", b,
          "325D-89|McL| >=", 898128000 * (325*b-89), flush=True)

# Construct HS on its graph, for exact cyclic-class calculations.
adj = [set() for _ in range(100)]
def edge(i,j):
    adj[i].add(j)
    adj[j].add(i)
for i in range(22):
    edge(i,99)
for j,b in enumerate(blocks):
    for i in b:
        edge(i,22+j)
    for k in range(j):
        if b.isdisjoint(blocks[k]):
            edge(22+j,22+k)
assert all(len(a)==22 for a in adj)

def lift(root, images=None):
    nbr = sorted(adj[root])
    ix = {v:i for i,v in enumerate(nbr)}
    residue = {frozenset(ix[z] for z in adj[y] & adj[root]):y
               for y in range(100) if y != root and y not in ix}
    assert len(residue)==77
    p = images if images is not None else design_iso(list(residue))
    a = [nbr[j] for j in p]
    a += [residue[frozenset(p[i] for i in b)] for b in blocks] + [root]
    assert all({a[z] for z in adj[y]} == adj[a[y]] for y in range(100))
    return Permutation(a)

base = [lift(99, p.array_form) for p in even_gens]
move = lift(0)
HS = PermutationGroup(base + [move**-1 * p * move for p in base])
assert HS.order() == 44352000 and HS.is_transitive()
# A short reproducible generating pair avoids repeating the construction.
for _ in range(40):
    pair = [HS.coset_unrank(rng.randrange(44352000)) for _ in range(2)]
    if PermutationGroup(pair).order() == 44352000:
        print("HS degree 100 generator images (zero-based):")
        for p in pair:
            print(p.array_form)
        break
else:
    print("HS degree 100 generators:", [p.array_form for p in HS.generators])
```
