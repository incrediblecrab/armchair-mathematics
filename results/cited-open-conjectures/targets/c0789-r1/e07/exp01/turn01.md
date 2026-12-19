```python
from itertools import combinations, permutations
from collections import Counter

edges = list(combinations(range(16), 2))
idx = {e: i for i, e in enumerate(edges)}
def bit(x, y):
    return 1 << idx[tuple(sorted((x, y)))]
def mask(es):
    return sum(bit(x, y) for x, y in es)
def rot(x, t):
    return (x + t) % 13 if x < 13 else x
def orbit(es):
    return tuple(mask((rot(x,t), rot(y,t)) for x,y in es) for t in range(13))

pencil = [(1 << 120) | mask(e for e in edges if v in e) for v in range(16)]
H = mask(list(combinations((13,14,15), 2)) + [(x,(x+1)%13) for x in range(13)])
base = pencil + [H]

def rectangle_test(rows):
    piv = {}
    for i, u in enumerate(rows):
        for j in range(i):
            z = u & rows[j]
            assert z.bit_count() == 2, (i,j,z.bit_count())
            lo = z & -z
            a, b = lo.bit_length()-1, (z ^ lo).bit_length()-1
            q = 1
            for row in (i,j):
                q ^= (1 << (1+121*row+a)) | (1 << (1+121*row+b))
            while q > 1:
                h = q.bit_length()-1
                if h not in piv:
                    piv[h] = q
                    break
                q ^= piv[h]
            if q == 1:
                return False
    return True

# The common triangle edge consumes one of the two intersections with
# every nonidentity translate. Thus each moving step class has at most
# two centers: two centers not opposite would repeat their difference
# in the reflected pair. The 11 moving edges force counts (1,2,2,2,2,2).
# The five opposite-center pairs and the third fixed vertex's neighbor
# pair must give six distinct unsigned translate differences 2c.
def seed(profile, role):
    p,q,r = role
    a, *centers = profile
    es = [(p,q),(p,0),(q,0),(r,a),(r,13-a),(6,7)]
    for d,c in zip(range(2,7), centers):
        h = (7*d) % 13
        for m in (c,-c):
            es.append(((m-h)%13,(m+h)%13))
    return es

roles = [(13,14,15), (13,15,14), (14,15,13)]
degrees = []
for pr in permutations(range(1,7)):
    es = seed(pr, roles[0])
    deg = Counter(x for e in es for x in e)
    if all(deg[v] == 2 for v in range(16)):
        degrees.append(pr)
orbits = [{pr: orbit(seed(pr,role)) for pr in degrees} for role in roles]
valid = []
signed = []
for pr in degrees:
    O = orbits[0][pr]
    if (H & O[0]).bit_count() != 2 or any((O[0]&u).bit_count()!=2 for u in O[1:]):
        continue
    valid.append(pr)
    if rectangle_test(base + list(O)):
        signed.append(pr)

print("profiles, degree-correct, self-intersection-correct, individually signable:",
      720, len(degrees), len(valid), len(signed))
print("by third vertex neighbor a, unsigned:", sorted(Counter(p[0] for p in valid).items()),
      "signed:", sorted(Counter(p[0] for p in signed).items()))
print("signed profiles (a,c2,...,c6):", signed)

def compatible(i,p,j,q):
    u = orbits[i][p][0]
    return all((u&v).bit_count()==2 for v in orbits[j][q])

adj = {p: {q for q in valid if compatible(0,p,1,q)} for p in valid}
# Permuting the three fixed vertices takes any ordered pair of distinct
# roles to any other and leaves the profile coordinates unchanged.
assert all((q in adj[p]) == (p in adj[q]) for p in valid for q in valid)
triples = [(p,q,r) for p in valid for q in adj[p] for r in adj[p]&adj[q]]
print("compatible ordered pairs and triples before signs:",
      sum(map(len,adj.values())), len(triples))

S = set(signed)
spairs = {(p,q) for p in S for q in adj[p]&S
          if rectangle_test(base + list(orbits[0][p]) + list(orbits[1][q]))}
strips = [(p,q,r) for p,q,r in triples
          if all(pair in spairs for pair in ((p,q),(p,r),(q,r)))
          and rectangle_test(base + list(orbits[0][p]) + list(orbits[1][q]) + list(orbits[2][r]))]
print("compatible ordered pairs and triples after unrestricted flag XOR:",len(spairs),len(strips))
print("surviving signed triples:",strips[:20])
```
