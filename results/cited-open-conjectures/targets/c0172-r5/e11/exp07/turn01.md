```python
from itertools import product, combinations
from collections import Counter
from pysat.solvers import Solver

# Sector i has corners (outer i, outer j, inner j, inner i), j=i+1 mod 7.
# 0 and 1 are the two single-edge diagonals; 2 is the four-spoke center
# obtained from either length-two orientation.
def disk(word):
    faces = []
    n = 17  # outer 0..6, inner 7..13, hub 14, bare apices 15,16
    for i, t in enumerate(word):
        j = (i + 1) % 7
        a, b, c, d = i, j, 7+j, 7+i
        if t == 0:
            faces.extend([(a,b,c), (a,c,d)])
        elif t == 1:
            faces.extend([(a,b,d), (b,c,d)])
        else:
            faces.extend([(a,b,n), (b,c,n), (c,d,n), (d,a,n)])
            n += 1
        faces.append((14,d,c))
    fans = [(15,0,1),(15,1,2),(15,2,3),
            (16,0,6),(16,6,5),(16,5,4)]
    adj = [set() for _ in range(n)]
    edgefreq = Counter()
    for f in faces + fans:
        for a,b in combinations(f,2):
            assert a != b
            adj[a].add(b)
            adj[b].add(a)
            edgefreq[tuple(sorted((a,b)))] += 1
    assert {e for e,k in edgefreq.items() if k == 1} == {
        (0,15),(3,15),(3,4),(4,16),(0,16)}
    assert max(edgefreq.values()) == 2 and n-len(edgefreq)+len(faces)+len(fans)==1
    assert adj[15]=={0,1,2,3} and adj[16]=={0,4,5,6}
    return faces, adj

def col(v,c):
    return 4*v+c+1

def test(word):
    faces, adj = disk(word)
    n = len(adj)
    clause = []
    for v in range(n):
        clause.append([col(v,c) for c in range(4)])
        clause.extend([[-col(v,c),-col(v,d)] for c,d in combinations(range(4),2)])
    # Seek a single witness for EVERY subset of triangle marks at once:
    # make every markable face rainbow but impose no properness on the fans.
    edges = {tuple(sorted(e)) for f in faces for e in combinations(f,2)}
    for a,b in edges:
        clause.extend([[-col(a,c),-col(b,c)] for c in range(4)])
    clause.extend([[col(14,3)],[col(7,0)],[col(8,1)]])  # rainbow cone face
    gu, gv = 4*n+1, 4*n+2
    for v, nb in enumerate(adj):
        assert len(nb) >= 3
        guard = [-gu] if v==15 else [-gv] if v==16 else []
        for pair in combinations(range(4),2):
            clause.append(guard+[col(w,c) for w in nb for c in pair])
    with Solver(name='g4', bootstrap_with=clause) as s:
        if s.solve(assumptions=[gu,gv]):
            pos = {p for p in s.get_model() if p>0}
            phi = tuple(next(c for c in range(4) if col(v,c) in pos) for v in range(n))
            assert all(len({phi[w] for w in nb}) >= min(3,len(nb)) for nb in adj)
            assert all(len({phi[w] for w in f})==3 for f in faces)
            return "both", phi
        left = s.solve(assumptions=[gu,-gv])
        right = s.solve(assumptions=[-gu,gv])
        base = left or right or s.solve(assumptions=[-gu,-gv])
        return ("separately" if left and right else "one" if left or right
                else "neither" if base else "base-infeasible"), None

counts = Counter()
labelled_markings = Counter()
examples = {}
for word in product(range(3), repeat=7):
    mirror = tuple((1,0,2)[t] for t in reversed(word))
    if word > mirror:
        continue
    multiplicity = 1 + (word != mirror)
    status, phi = test(word)
    k = word.count(2)
    counts[k,status] += multiplicity
    labelled_markings[status] += multiplicity * (1 << (21+2*k))
    examples.setdefault(status, (word,phi))
print("labelled geometries by (# four-spoke sectors, universal-witness status):")
print(sorted(counts.items()))
print("labelled marked cases in each status (failures of this sufficient test are inconclusive):")
print(dict(labelled_markings))
print("first examples (word, full witness in vertex order if found):", examples)
```
