```python
from itertools import combinations, product
from collections import Counter
from pysat.solvers import Solver

C = range(4)
T = list(combinations(range(4), 3))
B = [(p, 2+i, 2+(i+1)%5) for p in (0, 1) for i in range(5)]

def atom(faces, deleted=None):
    V = sorted(set().union(*map(set, faces)) - {deleted})
    F = [tuple(x for x in f if x != deleted) for f in faces]
    N = {v: set() for v in V}
    for f in F:
        for x, y in combinations(f, 2):
            N[x].add(y)
            N[y].add(x)
    return V, F, N

def assignments(V):
    return (dict(zip(V, a)) for a in product(C, repeat=len(V)))

def normalized(a):
    return tuple(dict.fromkeys(a)) == tuple(range(len(set(a))))

def bare_table(faces, deleted):
    V, F, N = atom(faces, deleted)
    port = F[0]
    interior = set(V) - set(port)
    table = set()
    for c in assignments(V):
        colors = tuple(c[v] for v in port)
        if not normalized(colors):
            continue
        if not all(len({c[w] for w in N[v]}) >= min(3, len(N[v])) for v in interior):
            continue
        masks = tuple(sum(1 << t for t in {c[w] for w in N[v] & interior}) for v in port)
        counts = tuple(min(3, len(N[v] & interior)) for v in port)
        table.add((colors, masks, counts))
    return sorted(Counter(a for a, m, d in table).items())

for name, faces, deleted in [
    ("T", T, None), ("T-0", T, 0), ("B", B, None),
    ("B-pole", B, 0), ("B-rim", B, 2)
]:
    print("bare exact interface rows by normalized colors", name, bare_table(faces, deleted))

# Test a sufficient inductive interface guarantee for an intact filled face:
# a prescribed rainbow boundary extends with every vertex, corners included,
# seeing three colors inside the filled triangle (including its sides).
def intact_induction(faces):
    V, F, N = atom(faces)
    port, slots = F[0], F[1:]
    ways = [0] * (1 << len(slots))
    for c in assignments(V):
        if tuple(c[v] for v in port) != (0, 1, 2):
            continue
        bad = sum(1 << v for v in V if len({c[w] for w in N[v]}) < 3)
        ok = sum(1 << i for i, f in enumerate(slots) if len({c[v] for v in f}) == 3)
        s = ok
        while True:
            covered = 0
            for i, f in enumerate(slots):
                if s >> i & 1:
                    covered |= sum(1 << v for v in f)
            if not (bad & ~covered):
                ways[s] += 1
            if not s:
                break
            s = (s-1) & ok
    failures = [s for s, w in enumerate(ways) if not w]
    print("intact induction", len(V), "patterns", len(ways), "minimum witnesses",
          min(ways), "failed", len(failures), "first failed masks", failures[:12])

intact_induction(T)
intact_induction(B)

# Independent exact root sweep. Each face can receive one tetrahedron before
# the puncture, including faces incident to the deleted vertex. At a punctured
# face the guard has just two neighbors, not three.
def guarded_root(faces, deleted, subset):
    V, F, N = atom(faces, deleted)
    for i, f in enumerate(F):
        if subset >> i & 1:
            w = 10+i
            N[w] = set(f)
            for v in f:
                N[v].add(w)
    return N

def var(v, t):
    return 1 + 4*v + t

def root_sweep(name, faces, deleted, poles):
    hist, first, witness = Counter(), {}, None
    for s in range(1 << len(faces)):
        N = guarded_root(faces, deleted, s)
        cnf = []
        for v, nb in N.items():
            cnf.append([var(v, t) for t in C])
            cnf.extend([-var(v,a), -var(v,b)] for a,b in combinations(C, 2))
            k = min(3, len(nb))
            if k:
                for forbidden in combinations(C, k-1):
                    cnf.append([var(w,t) for w in nb for t in C if t not in forbidden])
        with Solver(name="g3", bootstrap_with=cnf) as solver:
            cases = ([("E", [var(0,0), var(1,0)]), ("D", [var(0,0), var(1,1)])]
                     if poles else [("Y", [])])
            key = ""
            for tag, assumptions in cases:
                if solver.solve(assumptions=assumptions):
                    pos = set(solver.get_model())
                    c = {v: next(t for t in C if var(v,t) in pos) for v in N}
                    assert all(len({c[w] for w in nb}) >= min(3,len(nb))
                               for nb in N.values())
                    key += tag
        key = key or "UNSAT"
        hist[key] += 1
        first.setdefault(key, s)
        if key == "UNSAT" and witness is None:
            witness = {v: sorted(nb) for v,nb in N.items()}
    print("root", name, dict(hist), "first face masks", first, "first rejecting graph", witness)

root_sweep("T punctured", T, 0, False)
root_sweep("B intact control", B, None, True)
root_sweep("B pole punctured", B, 0, False)
root_sweep("B rim punctured", B, 2, True)
```
