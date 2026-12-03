```python
from collections import Counter
from itertools import combinations, permutations, product
from operator import itemgetter

def inv(g):
    h = bytearray(len(g))
    for i, j in enumerate(g):
        h[j] = i
    return bytes(h)

def lut(g):
    return bytes.maketrans(bytes(range(len(g))), g)

def generate(gens, expected):
    identity = bytes(range(len(gens[0])))
    maps = [lut(g) for g in gens]
    seen, todo = {identity}, [identity]
    while todo:
        a = todo.pop()
        for m in maps:
            b = a.translate(m)
            if b not in seen:
                seen.add(b)
                todo.append(b)
        assert len(seen) <= expected
    assert len(seen) == expected
    return seen

def class_scan(ambient, inner_gens):
    remaining = set(ambient)
    rules = [(itemgetter(*inv(g)), lut(g)) for g in inner_gens]
    sizes, widths = Counter(), Counter()
    while remaining:
        orb = [remaining.pop()]
        for x in orb:
            for rearrange, m in rules:
                b = bytes(rearrange(x)).translate(m)
                if b in remaining:
                    remaining.remove(b)
                    orb.append(b)
        n = len(orb)
        sizes[n] += 1
        if n in (15, 21, 33):
            T = [[bytes(x[i] for i in inv(y)).translate(lut(y))
                  for y in orb] for x in orb]
            width = {len(set(row)) for row in T}
            assert len(width) == 1
            w = width.pop()
            widths[n, w] += 1
            if w == n:
                ix = {x:i for i, x in enumerate(orb)}
                print("LATIN TABLE", [[ix[a] for a in row] for row in T])
    assert sum(n*c for n, c in sizes.items()) == len(ambient)
    return sizes, widths

# Aut(PSL(3,4)) on the 21 projective points and 21 dual points.
# Include diagonal, field and graph automorphisms, not just collineations.
M = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
def norm(v):
    a = next(x for x in v if x)
    return tuple(M[M[a].index(1)][x] for x in v)
P = sorted({norm(v) for v in product(range(4), repeat=3) if any(v)})
assert len(P) == 21
pos = {v:i for i, v in enumerate(P)}
def perm(f, dual):
    return bytes([pos[norm(f(v))] for v in P] +
                 [21 + pos[norm(dual(v))] for v in P])
def transvection(i, j, t):
    def act(v):
        w = list(v)
        w[i] ^= M[t][w[j]]
        return w
    return act
shift = lambda v: (v[2], v[0], v[1])
sl = [perm(shift, shift)] + [
    perm(transvection(0,1,t), transvection(1,0,t)) for t in (1,2)]
diag = perm(lambda v: (M[2][v[0]],v[1],v[2]),
            lambda v: (M[3][v[0]],v[1],v[2]))
square = lambda v: tuple(M[x][x] for x in v)
graph = bytes([*range(21,42), *range(21)])
assert len(generate(sl, 20160)) == 20160
aut = generate(sl + [diag, perm(square, square), graph], 241920)
sizes, widths = class_scan(aut, sl)
print("PSL(3,4) on full automorphism group: smallest nonidentity orbit",
      min(n for n in sizes if n > 1), "target (size,row width):", dict(widths),
      flush=True)
del aut

# Independent Mathieu calculation. Reconstruct the Steiner hexads rather
# than presuppose a particular labeling of the extra M12 generator.
def cycles(n, *cs):
    g = bytearray(range(n))
    for c in cs:
        for i, j in zip(c, c[1:]+c[:1]):
            g[i-1] = j-1
    return bytes(g)
a = cycles(12, tuple(range(1,12)))
b = cycles(12, (3,7,11,8), (4,10,5,6))
m11 = generate([a,b], 7920)
s11, w11 = class_scan(m11, [a,b])
print("M11: smallest nonidentity class", min(n for n in s11 if n > 1),
      "target (size,row width):", dict(w11), flush=True)

pentads = set(combinations(range(11),5))
while pentads:
    B = pentads.pop()
    orb = {tuple(sorted(g[i] for i in B)) for g in m11}
    pentads.difference_update(orb)
    if len(orb) == 66:
        break
assert len(orb) == 66
hexads = {frozenset(B + (11,)) for B in orb}
U = frozenset(range(12))
hexads |= {U-H for H in hexads}
assert len({s for H in hexads for s in combinations(sorted(H),5)}) == 792
prefix = (0,1,2,3,11)
for tail in permutations(sorted(U-set(prefix))):
    g = bytes(prefix+tail)
    if all(frozenset(g[i] for i in H) in hexads for H in hexads):
        break
else:
    raise AssertionError("M12 generator not found")
m12 = generate([a,b,g], 95040)
s12, w12 = class_scan(m12, [a,b,g])
least = min(n for n in s12 if n > 1)
print("M12: smallest nonidentity class", least, "target (size,row width):",
      dict(w12), flush=True)

# Out(M12) has order two. For a hypothetical latin M12-orbit C of
# outer automorphisms, xy lies in M12. Distinct x,y cannot commute
# (otherwise x*y=x=x*x). Thus xy != 1. Hurwitz rotation
# (x,y) -> (xyx^-1,x) preserves its product and has no cycles of
# length 1 or 2 on distinct pairs. Each product has >=3 decompositions,
# while the products contain a whole nonidentity M12 conjugacy class.
for n in (15,21,33):
    bound = n*(n-1)//3
    print("M12 outer latin product bound:", n, bound, "<", least,
          bound < least)
```
