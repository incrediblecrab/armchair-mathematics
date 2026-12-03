```python
from itertools import product, combinations

R = (0, 1, 2, 3)
types = {"0101":"A", "0102":"B", "0121":"C", "0123":"D"}

def pattern(w):
    names = {}
    return ''.join(str(names.setdefault(x, len(names))) for x in w)

def neighborhoods(faces):
    n = 1 + max(max(f) for f in faces)
    N = [set() for _ in range(n)]
    for f in faces:
        for u,v in zip(f, f[1:] + f[:1]):
            assert u != v
            N[u].add(v)
            N[v].add(u)
    return N

def sees(c, ns):
    return len({c[u] for u in ns}) >= min(3,len(ns))

def guard(faces, first):
    return [(u,v,g) for g,f in enumerate(faces,first)
            for u,v in zip(f,f[1:] + f[:1])]

# These test disks can close the other side of a cap to make a sphere
# triangulation. Determine their exact interior-valid supports, without
# imposing any condition on their rim vertices or requiring properness.
tests = {
    "diagonal 02": guard([(0,1,2),(0,2,3)],4),
    "diagonal 13": guard([(0,1,3),(1,2,3)],4),
    "guarded wheel": guard([(i,(i+1)%4,4) for i in R],5)
}
words = sorted({pattern(w) for w in product(R,repeat=4)})
requirements = []
for name, fs in tests.items():
    N = neighborhoods(fs)
    counts = {}
    for w in words:
        rim = tuple(map(int,w))
        n = sum(all(sees(rim+x,ns) for ns in N[4:])
                for x in product(R,repeat=len(N)-4))
        if n: counts[w] = n
    assert set(counts) <= types.keys()
    requirements.append({types[w] for w in counts})
    print(name, "interior lifts per fixed rim word:", counts)

# A proposed test diagonal already present in the input cap would give
# parallel edges. Instead split that cap along its diagonal into triangle
# disks. Closing each by ONE degree-three guard forces a rainbow boundary.
# Enumerate the rim choices obtained by independently relabeling these
# triangles and agreeing on both ends of the chord.
for a in (0,1):
    b = (a+2)%4
    other = [(a+1)%4,(a+3)%4]
    pats = {types[pattern(w)] for w in product(R,repeat=4)
            if all(len({w[a],w[b],w[j]}) == 3 for j in other)}
    print("duplicate diagonal fallback", (a,b), "rainbow triangle gluings:", sorted(pats))
    assert requirements[a] <= pats

holes = ((0,1,7,3),(1,4,8,7))
faces = ((0,2,8,3),)+holes+((0,1,6),(0,2,4),(0,4,6),(1,4,6),
                               (2,4,8),(3,5,7),(3,5,8),(5,7,8))
FN = neighborhoods(faces)
witness = {}
for rest in product(R,repeat=6):
    c = [0,1,rest[0],rest[1],2,*rest[2:]]
    if not all(sees(c,ns) for ns in FN): continue
    pats = [pattern(c[v] for v in h) for h in holes]
    if all(p in types for p in pats):
        witness.setdefault(''.join(types[p] for p in pats), ''.join(map(str,c)))
print("frame-only witnesses, vertex order 0..8:", sorted(witness.items()))

supports = [set(s) for k in range(5) for s in combinations("ABCD",k)
            if all(set(s) & req for req in requirements)]
mins = sorted(''.join(sorted(s)) for s in supports if not any(t < s for t in supports))
print("all inclusion-minimal supports hitting the three requirements:", mins)
print("rows/columns in that order; entries are witnessed frame pairs:")
for p in mins:
    row = [next((x+y for x in p for y in q if x+y in witness), None) for q in mins]
    assert all(row)
    print(p, *row)
print("allowed support sets:", len(supports), "ordered pairs:",
      len(supports)**2, "empty:",
      sum(not any(x+y in witness for x in p for y in q) for p in supports for q in supports))
```
