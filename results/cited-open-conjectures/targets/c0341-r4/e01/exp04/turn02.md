```python
from itertools import product, permutations, combinations
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc

# Exhaust the 2 x 2 x 1 cuboid surface mesh with <=8 singly subdivided
# edges, odd girth exactly 7, and all choices of intact facial square ports.
D = (2, 2, 1)
V = list(product(*(range(d+1) for d in D)))
def shift(p, a):
    return tuple(x + (i == a) for i,x in enumerate(p))
F = []
for a,b in combinations(range(3), 2):
    c = 3-a-b
    for p in V:
        if p[a] < D[a] and p[b] < D[b] and p[c] in (0,D[c]):
            F.append(tuple(V.index(q) for q in
                           (p, shift(p,a), shift(shift(p,a),b), shift(p,b))))
def edge(x,y):
    return tuple(sorted((x,y)))
E = sorted({edge(f[i],f[(i+1)%4]) for f in F for i in range(4)})
FE = [tuple(E.index(edge(f[i],f[(i+1)%4])) for i in range(4)) for f in F]
FM = [sum(1<<e for e in f) for f in FE]
N = [set() for _ in V]
for u,v in E:
    N[u].add(v)
    N[v].add(u)
squares = {frozenset((u,v,x,y)) for u,v in combinations(range(len(V)),2)
           for x,y in combinations(N[u]&N[v],2)}
assert squares == {frozenset(f) for f in F}
assert (len(V),len(E),len(F)) == (18,32,16)
autos = []
for pi in permutations(range(3)):
    if tuple(D[i] for i in pi) != D:
        continue
    for flip in product(range(2),repeat=3):
        h = [V.index(tuple(D[j]-p[i] if flip[j] else p[i]
                           for j,i in enumerate(pi))) for p in V]
        autos.append(tuple(E.index(edge(h[u],h[v])) for u,v in E))

P = lambda v,c: 1+5*v+c
gate = lambda f: 1+5*len(V)+f
pairs5 = list(combinations(range(5),2))
palette = []
for v in range(len(V)):
    palette += [[P(v,c) for c in range(5) if c!=i] for i in range(5)]
    palette += [[-P(v,c) for c in t] for t in combinations(range(5),3)]
for i,f in enumerate(F):
    for u,v in ((f[0],f[2]),(f[1],f[3])):
        palette += [[-gate(i),-P(u,c),P(v,c)] for c in range(5)]

def test_ports(mask):
    intact = [i for i,f in enumerate(FM) if not f&mask]
    tests = [(i,j) for i,j in combinations(intact,2) if set(F[i]).isdisjoint(F[j])]
    tests += [(i,) for i in intact]  # also certify caps without a disjoint second port
    good, bad, queries = set(), [], 0
    witness = None
    with Solver(name='g4', bootstrap_with=palette) as s:
        for e,(u,v) in enumerate(E):
            if mask>>e&1:
                for a,b in pairs5:  # overlap iff the length-2 path can be filled
                    s.add_clause([-P(u,a),-P(u,b),P(v,a),P(v,b)])
            else:
                for c in range(5):
                    s.add_clause([-P(u,c),-P(v,c)])
        for test in tests:
            if test in good:
                continue
            queries += 1
            q = F[test[0]]
            pins = [P(v,c) for j,v in enumerate(q)
                    for c in ((0,1) if j%2==0 else (2,3))]
            if not s.solve(assumptions=pins+[gate(i) for i in test[1:]]):
                bad.append(test)
                continue
            model = set(s.get_model())
            word = tuple(sum(1<<c for c in range(5) if P(v,c) in model)
                         for v in range(len(V)))
            assert all(p.bit_count()==2 for p in word)
            assert all(bool(word[u]&word[v]) == bool(mask>>e&1)
                       for e,(u,v) in enumerate(E))
            alt = {i for i in intact if word[F[i][0]]==word[F[i][2]]
                                   and word[F[i][1]]==word[F[i][3]]}
            assert set(test)<=alt
            good.update(t for t in tests if set(t)<=alt)
            if witness is None and len(test)==2:
                witness = (hex(mask),test,word)
    return Counter(map(len,tests)), Counter(map(len,bad)), bad, queries, witness

# The base is bipartite. A short odd cycle after subdivision must be a
# base square with exactly one subdivision. All even facial parities
# imply bipartiteness, since the faces span the cycle space on the sphere.
# Thus forbid degree 1 on every face and require degree 3 on some face.
base = []
for i,f in enumerate(FE):
    vs = [e+1 for e in f]
    for v in vs:
        base.append([-v]+[w for w in vs if w!=v])
    flag = 1+len(E)+i
    base += [[-flag,a,b] for a,b in combinations(vs,2)]
    base.append([-flag]+[-a for a in vs])
base.append(list(range(len(E)+1,len(E)+len(F)+1)))
print("faces (vertex IDs lexicographic in x,y,z):", F, flush=True)
print("columns: subdivisions, labeled masks, mask orbits, cap tests, block tests,"
      " failed caps, failed blocks, SAT color queries (tests per orbit representative)", flush=True)
examples, misses = [], []
for r in range(3,9):
    card = CardEnc.equals(lits=list(range(1,len(E)+1)),bound=r,top_id=len(E)+len(F))
    raw = orbits = queries = 0
    tests, failures = Counter(), Counter()
    with Solver(name='g4', bootstrap_with=base+card.clauses) as s:
        while s.solve():
            model = set(s.get_model())
            chosen = [e for e in range(len(E)) if e+1 in model]
            assert len(chosen)==r
            orbit = {sum(1<<h[e] for e in chosen) for h in autos}
            for m in orbit:
                s.add_clause([-(e+1) for e in range(len(E)) if m>>e&1])
            mask = min(orbit)
            counts = [(f&mask).bit_count() for f in FM]
            assert 1 not in counts and 3 in counts
            raw += len(orbit)
            orbits += 1
            t,b,failed,n,w = test_ports(mask)
            tests.update(t)
            failures.update(b)
            queries += n
            if failed and len(misses)<12:
                misses.append((hex(mask),failed))
            if w and (not examples or (r,mask)>(examples[0],examples[1])):
                examples = [r,mask,w]
    print(r,raw,orbits,tests[1],tests[2],failures[1],failures[2],queries,flush=True)
print("alternating-profile failures (not fractional obstructions):",misses)
print("explicit alternating/alternating witness (edge mask, face IDs, palette bitsets):",
      examples[-1] if examples else None)
```
