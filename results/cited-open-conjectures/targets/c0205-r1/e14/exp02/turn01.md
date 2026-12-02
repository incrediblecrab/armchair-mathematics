```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from math import factorial, prod
from hashlib import sha256
from pysat.solvers import Glucose3

V = range(8)
B = [tuple(i for i in V if m >> i & 1) for m in range(256)]
F = 255
types = [(n, c) for n in range(1, 14) for c in range(2 if n % 2 else 1)]
shapes = [s for s in combinations_with_replacement(types, 4)
          if sum(n for n, c in s) == 16
          and sum(n//2 + (n % 2)*(1-c) for n, c in s) == 8]

def forest(shape):
    nxt = [0, 0]
    E = []
    for n, c in shape:
        path = []
        for j in range(n):
            col = (c+j) % 2
            path.append((col, nxt[col]))
            nxt[col] += 1
        for a, b in zip(path, path[1:]):
            E.append((a[1], b[1]) if a[0] == 0 else (b[1], a[1]))
    assert nxt == [8, 8] and len(set(E)) == 12
    return E  # (Y index, X index)

def formula(E):
    cnf, covers, matrices = [], [[] for _ in E], []
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def margin(lits, lo, hi):
        cnf.extend(list(t) for t in combinations(lits, len(lits)-lo+1))
        cnf.extend([-a for a in t] for t in combinations(lits, hi+1))
    for side in range(2):
        pairs = [(p[side], p[1-side]) for p in E]
        H = [sum(1 << j for i, j in pairs if i == v) for v in V]
        r = [5 - m.bit_count() for m in H]
        A = [[var() if i != j else 0 for j in V] for i in V]
        matrices.append(A)
        for i in V:
            margin([A[i][j] for j in V if j != i], r[i], r[i])
            margin([A[j][i] for j in V if j != i], 3, 4)
        for U in range(1, 256):
            union = repeated = 0
            for i in B[U]:
                repeated |= union & H[i]
                union |= H[i]
            t = 4 - union.bit_count()
            if t < 0:
                continue
            outside = B[F ^ U]
            # Every pure subset needs boundary >=4 in a strongly 4-connected graph.
            if t > len(outside):
                cnf.append([])
                continue
            if t:
                for T in combinations(outside, t-1):
                    cnf.append([A[i][j] for i in B[U] for j in outside if j not in T])
            marked = [e for e, (i, j) in enumerate(pairs)
                      if U >> i & 1 and not (repeated >> j & 1)]
            if not marked:
                continue
            if any(r[i] > len(B[U])-1+t for i in B[U]):
                continue
            for T in combinations(outside, t):
                W = [j for j in outside if j not in T]
                # A column of W has only 7-|U| potential interior predecessors.
                capacity = 7 - len(B[U])
                if W and (capacity < 3 or (capacity == 3 and len(W) > 4)):
                    continue
                p = var()
                cnf.extend([-p, -A[i][j]] for i in B[U] for j in W)
                for e in marked:
                    covers[e].append(p)
    return cnf, covers, matrices

cuts = [sum(1 << i for i in s) for k in range(4)
        for s in combinations(range(16), k)]
assert len(cuts) == 697
def transpose(A):
    return [sum(1 << i for i in range(16) if A[i] >> j & 1) for j in range(16)]
def strong(A, AT, cut):
    live = 65535 ^ cut
    root = live & -live
    for M in (A, AT):
        seen = frontier = root
        while frontier:
            b = frontier & -frontier
            new = M[b.bit_length()-1] & live & ~seen
            frontier = (frontier ^ b) | new
            seen |= new
        if seen != live:
            return False
    return True

def actual_mask(E, side, rows):
    pairs = [(p[side], p[1-side]) for p in E]
    result = 0
    for U in range(1, 256):
        inside = once = twice = 0
        for i in B[U]:
            inside |= rows[i]
        for i, j in pairs:
            if U >> i & 1:
                twice |= once & (1 << j)
                once |= 1 << j
        boundary = (inside & ~U).bit_count() + once.bit_count()
        assert boundary >= 4
        if boundary == 4:
            for e, (i, j) in enumerate(pairs):
                if U >> i & 1 and not (twice >> j & 1):
                    result |= 1 << e
    return result

def check_model(E, matrices, model):
    pos = set(v for v in model if v > 0)
    Y, XR = [[sum(1 << j for j in V if A[i][j] in pos) for i in V]
             for A in matrices]
    masks = actual_mask(E, 0, Y), actual_mask(E, 1, XR)
    assert masks[0] | masks[1] == 4095
    def matched(M):
        return [j for j in V if sum((m >> j) & 1 for m in M) == 3]
    mx, my = matched(XR), matched(Y)
    assert len(mx) == len(my) == 4
    for perm in permutations(my):
        A = [sum(1 << j for j in V if XR[j] >> i & 1) for i in V] + [m << 8 for m in Y]
        for y, x in E:
            A[8+y] |= 1 << x
        for x, y in zip(mx, perm):
            A[x] |= 1 << (8+y)
        AT = transpose(A)
        assert [(a.bit_count(), b.bit_count()) for a, b in zip(A, AT)] == [(4,5)]*8+[(5,4)]*8
        if all(strong(A, AT, s) for s in cuts):
            seps = []
            for y, x in E:
                D = A.copy()
                D[8+y] ^= 1 << x
                DT = transpose(D)
                s = next(s for s in cuts if not strong(D, DT, s))
                seps.append((8+y, x, tuple(i for i in range(16) if s >> i & 1)))
            return A, masks, seps
    return None

stats = Counter()
support = Counter()
manifest = sha256()
survivors = []
for shape in shapes:
    E = forest(shape)
    aut = prod(factorial(k) for k in Counter(shape).values()) * 2**sum(n >= 3 and n % 2 for n,c in shape)
    labelled = factorial(8)**2 // aut
    stats["colored_shapes"] += 1
    stats["labelled_forests"] += labelled
    base, cover, matrices = formula(E)
    count = sum(bool(c) for c in cover)
    support[count] += 1
    with Glucose3(bootstrap_with=base+cover) as sol:
        sat = sol.solve()
        manifest.update(repr((shape, labelled, count, sat)).encode()+b"\n")
        if not sat:
            stats["no_covering_join"] += 1
        else:
            stats["covering_join_shapes"] += 1
            model = sol.get_model()
            answer = check_model(E, matrices, model)
            if answer is not None:
                print("COUNTEREXAMPLE: X=0..7, Y=8..15; successor bitmasks, two witness masks, separators:",
                      answer, flush=True)
                break
            survivors.append(shape)
else:
    print("All forest shapes processed.")
print("stats", dict(stats))
print("union of individually possible marks before joint degree/expansion SAT:", sorted(support.items()))
print("covering shapes with no passer in first joined model:", survivors)
print("shape/status manifest sha256", manifest.hexdigest())
```
