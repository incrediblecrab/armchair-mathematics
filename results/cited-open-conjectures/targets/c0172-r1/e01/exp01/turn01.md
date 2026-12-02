```python
import shutil
import subprocess
from collections import Counter
from itertools import combinations
from pysat.solvers import Solver

plantri = shutil.which("plantri")
print("Generator:", plantri or "exhaustive inverse fan insertion (plantri unavailable)", flush=True)

def plantri_maps(n):
    p = subprocess.run([plantri, "-c4", str(n)], capture_output=True, check=True)
    data = p.stdout
    header = b">>planar_code<<"
    assert data.startswith(header), (data[:40], p.stderr[:200])
    i = len(header)
    while i < len(data):
        assert data[i] == n
        i += 1
        rows = []
        for _ in range(n):
            j = data.index(0, i)
            rows.append(tuple(x - 1 for x in data[i:j]))
            i = j + 1
        yield tuple(rows)

def map_key(R, mark=None):
    # A directed root edge and orientation determine a BFS labeling of a map.
    sig = [(len(row), tuple(sorted(len(R[w]) for w in row))) for row in R]
    roots = [mark] if mark is not None else [v for v in range(len(R)) if sig[v] == min(sig)]
    best = None
    for r in roots:
        s = min(sig[b] for b in R[r])
        for b in R[r]:
            if sig[b] != s:
                continue
            for sign in (1, -1):
                ids = {r: 1}
                queue = [(r, b)]
                out = bytearray()
                for v, first in queue:
                    row = R[v]
                    i = row.index(first)
                    for _ in row:
                        w = row[i]
                        if w not in ids:
                            ids[w] = len(ids) + 1
                            queue.append((w, v))
                        out.append(ids[w])
                        i = (i + sign) % len(row)
                    out.append(0)
                code = bytes(out)
                if best is None or code < best:
                    best = code
    return best

def validate(R):
    n = len(R)
    assert sum(map(len, R)) == 6*n - 12
    for v, row in enumerate(R):
        assert len(row) >= 4 and v not in row and len(set(row)) == len(row)
        for i, w in enumerate(row):
            a, b = row[i-1], row[(i+1) % len(row)]
            assert set(row).intersection(R[w]) == {a, b}
            assert R[w][(R[w].index(v)-1) % len(R[w])] == b
    seen = {0}
    q = [0]
    for v in q:
        for w in R[v]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    assert len(seen) == n

def children(R):
    x = len(R)
    for z, row in enumerate(R):
        for d in (4, 5):
            if len(row) < d:
                continue
            for start in range(len(row)):
                ring = row[start:] + row[:start]
                arc = ring[:d-1]
                T = list(R)
                T[z] = (arc[0], x, arc[-1]) + ring[d-1:]
                for i, a in enumerate(arc):
                    old = R[a]
                    j = old.index(z)
                    if i == 0:
                        T[a] = old[:j] + (x,) + old[j:]
                    elif i == len(arc)-1:
                        T[a] = old[:j+1] + (x,) + old[j+1:]
                    else:
                        T[a] = old[:j] + (x,) + old[j+1:]
                yield tuple(T) + ((z,) + arc,)

def levels():
    if plantri:
        for n in range(6, 14):
            yield n, list(plantri_maps(n))
        return
    # Completeness: delete a minimum-degree vertex (degree 4 or 5). Its rim
    # is chordless. A new rim diagonal is forbidden only if its endpoints
    # have a common neighbor strictly outside the rim. Crossing forbidden
    # diagonals must have the same witness, by planarity in the exterior disk.
    # For a square this forces an octahedron (every triangle is facial).
    # For a pentagon this forces a witness adjacent to three consecutive rim
    # vertices, giving the middle one degree 4, contrary to minimum degree 5.
    # Thus outside the seed, the forbidden diagonals are noncrossing. At
    # most d-3 exist, so some rim vertex meets none. Fan-triangulate there:
    # each new triangle is facial. children() reverses precisely these moves.
    octa = tuple((4, (i-1)%4, 5, (i+1)%4) for i in range(4)) + ((0,1,2,3), (3,2,1,0))
    maps = [octa]
    for n in range(6, 14):
        yield n, maps
        if n < 13:
            nxt = {}
            for R in maps:
                for T in children(R):
                    k = map_key(T)
                    if k not in nxt:
                        nxt[k] = T
            maps = list(nxt.values())

def patterns(d):
    def grow(p):
        if len(p) == d:
            yield p
        else:
            for c in range(min(3, max(p)+1)+1):
                yield from grow(p+(c,))
    return list(grow((0,)))

pats = {d: patterns(d) for d in (4, 5)}
assert [len(pats[d]) for d in (4,5)] == [15,51]
pairs = list(combinations(range(4), 2))

def encode(R, r):
    A = {v: tuple(w for w in R[v] if w != r) for v in range(len(R)) if v != r}
    X = {(v,c): 4*i+c+1 for i,v in enumerate(A) for c in range(4)}
    F = []
    for v, nbr in A.items():
        assert len(nbr) >= 3
        F.append([X[v,c] for c in range(4)])
        F.extend([[-X[v,a], -X[v,b]] for a,b in pairs])
        # Every two-color set must be hit (equivalently, escape its complement).
        F.extend([[X[w,c] for w in nbr for c in pair] for pair in pairs])
    return A, X, F

def checked_refutation(F):
    with Solver(name="g4", bootstrap_with=F, with_proof=True) as s:
        assert not s.solve()
        proof = s.get_proof()
    clauses = list(map(tuple, F))
    additions = 0
    for line in proof:
        if line.startswith("d "):
            continue  # retaining deleted clauses preserves RUP soundness
        words = list(map(int, line.split()))
        assert words[-1] == 0
        C = tuple(words[:-1])
        true = {-lit for lit in C}
        conflict = any(-lit in true for lit in true)
        while not conflict:
            before = len(true)
            for D in clauses:
                if any(lit in true for lit in D):
                    continue
                remaining = [lit for lit in D if -lit not in true]
                if not remaining:
                    conflict = True
                    break
                if len(remaining) == 1:
                    true.add(remaining[0])
            if len(true) == before:
                break
        assert conflict, ("not RUP", C)
        clauses.append(C)
        additions += 1
    assert clauses[-1] == ()
    return additions

total = Counter()
by_drop = {}
hardest = {}
hardest_nonwheel = {}
controls = {}
for n, maps in levels():
    assert maps
    stats = {d: [] for d in (4,5)}
    raw = Counter()
    for R in maps:
        validate(R)
        seen = set()
        for r, rim in enumerate(R):
            d = len(rim)
            k = sum(len(R[w]) == 4 for w in rim)
            if d not in stats or k < 2:
                continue
            raw[d] += 1
            key = map_key(R, r)
            if key in seen:
                continue
            seen.add(key)
            A, X, F = encode(R, r)
            extending = []
            with Solver(name="g3", bootstrap_with=F) as s:
                for p in pats[d]:
                    if not s.solve(assumptions=[X[v,c] for v,c in zip(rim,p)]):
                        continue
                    model = set(s.get_model())
                    col = {v: next(c for c in range(4) if X[v,c] in model) for v in A}
                    assert tuple(col[v] for v in rim) == p
                    assert all(len({col[w] for w in nbr}) >= min(3,len(nbr)) for nbr in A.values())
                    extending.append("".join(map(str,p)))
            h = len(extending)
            if h == 0:
                print("ZERO: parent rotations =", R, "deleted =", r, "residual =", A, flush=True)
                print("Independently checked RUP additions including empty clause:", checked_refutation(F), flush=True)
                raise SystemExit
            wheel = n == d+2 and k == d
            if wheel:
                controls[d] = h
                assert h == {4:4, 5:5}[d]
            stats[d].append(h)
            by_drop.setdefault((d,k), Counter())[h] += 1
            for table in ([hardest] if wheel else [hardest, hardest_nonwheel]):
                if d not in table or h < table[d][0]:
                    table[d] = (h,n,r,rim,R,extending)
    total["parents"] += len(maps)
    for d in stats:
        total[d] += len(stats[d])
    print("n", n, "parents", len(maps), "rim: (raw marks, orbits, min patterns, max patterns)",
          {d:(raw[d], len(a), min(a,default=None), max(a,default=None)) for d,a in stats.items()}, flush=True)

assert controls == {4:4, 5:5}
print("Totals:", dict(total))
print("By (hole length,degree drops): (disks,min patterns,max patterns,disks attaining min)")
for dk, hist in sorted(by_drop.items()):
    print(dk, (sum(hist.values()), min(hist), max(hist), hist[min(hist)]))
print("Hardest (count,n,deleted,rim,parent rotations,extending patterns):", hardest)
print("Hardest excluding wheels:", hardest_nonwheel)
```
