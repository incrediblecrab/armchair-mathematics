```python
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pysat.solvers import Solver

def edge(a, b):
    return (a, b) if a < b else (b, a)

def rings(faces):
    n = 1 + max(map(max, faces))
    succ = [{} for _ in range(n)]
    for a, b, c in faces:
        succ[a][b], succ[b][c], succ[c][a] = c, a, b
    R = []
    for S in succ:
        row = [min(S)]
        while S[row[-1]] != row[0]:
            row.append(S[row[-1]])
        assert len(row) == len(S)
        R.append(tuple(row))
    return R

def canonical(R):
    # Root a rotation system at a directed edge, allowing global reflection.
    deg = list(map(len, R))
    freq = Counter(deg)
    d = min(freq, key=lambda x: (freq[x], x))
    best = None
    for u in range(len(R)):
        if deg[u] != d:
            continue
        nf = Counter(deg[v] for v in R[u])
        h = min(nf, key=lambda x: (nf[x], x))
        for v in R[u]:
            if deg[v] != h:
                continue
            for sign in (1, -1):
                order, parents = [u], [v]
                ids = {u: 0}
                code = bytearray()
                for i, x in enumerate(order):
                    row = R[x]
                    start = row.index(parents[i])
                    code.append(len(row))
                    for j in range(len(row)):
                        y = row[(start + sign*j) % len(row)]
                        if y not in ids:
                            ids[y] = len(order)
                            order.append(y)
                            parents.append(x)
                        code.append(ids[y])
                if best is None or code < best:
                    best = bytes(code)
    return best

def decode(code):
    R, i = [], 0
    while i < len(code):
        d = code[i]
        R.append(tuple(code[i+1:i+d+1]))
        i += d+1
    return R

def faces_of(R):
    return [(v, a, r[(i+1) % len(r)]) for v, r in enumerate(R)
            for i, a in enumerate(r) if v < min(a, r[(i+1) % len(r)])]

def children(code):
    R = decode(code)
    n = len(R)
    F = faces_of(R)
    for x, r in enumerate(R):
        for k in (2, 3):
            if k == 3 and len(r) < 5:
                continue
            for i in range(len(r)):
                arc = (r+r)[i:i+k+1]
                if k == 2 and x > arc[1]:
                    continue
                gone = {frozenset((x, a, b)) for a, b in zip(arc, arc[1:])}
                bd = (x,) + arc
                FF = [t for t in F if frozenset(t) not in gone]
                FF += [(n, a, bd[(j+1) % len(bd)]) for j, a in enumerate(bd)]
                yield canonical(rings(FF))

def unrestricted(adj):
    # Equality variables form an equivalence relation. Exactly one of the
    # three neighbour-pair equalities must be selected at each vertex.
    n = len(adj)
    E = {p: i+1 for i, p in enumerate(combinations(range(n), 2))}
    def eq(a, b):
        return E[edge(a, b)]
    C = [[-eq(a, b)] for a in range(n) for b in adj[a] if a < b]
    for a, b, c in combinations(range(n), 3):
        x, y, z = eq(a,b), eq(b,c), eq(a,c)
        C.extend(([-x,-y,z], [-x,y,-z], [x,-y,-z]))
    for row in adj:
        q = [eq(a,b) for a,b in combinations(row, 2)]
        C.append(q)
        C.extend([-x,-y] for x,y in combinations(q, 2))
    with Solver(name="m22", bootstrap_with=C) as S:
        if not S.solve():
            return None
        pos = set(S.get_model())
    parent = list(range(n))
    def root(a):
        while parent[a] != a:
            a = parent[a]
        return a
    for row in adj:
        (a,b), = [(a,b) for a,b in combinations(row, 2) if eq(a,b) in pos]
        parent[root(a)] = root(b)
    c = [root(a) for a in range(n)]
    assert all(c[a] not in {c[b] for b in adj[a]} and
               len({c[b] for b in adj[a]}) == 2 for a in range(n))
    return c

def test(R, marks):
    T = sorted(tuple(sorted(t)) for t in faces_of(R))
    E = {p: i for i,p in enumerate(sorted({e for t in T for e in combinations(t,2)}))}
    inc = [[] for _ in E]
    C = []
    def lit(e, k):
        return 3*e + k + 1
    for e in range(len(E)):
        q = [lit(e,k) for k in range(3)]
        C.append(q)
        C.extend([-a,-b] for a,b in combinations(q,2))
    for j,t in enumerate(T):
        es = [E[p] for p in combinations(t,2)]
        for e in es:
            inc[e].append(j)
        for ks in [(k,k,k) for k in range(3)] + list(permutations(range(3))):
            C.append([-lit(e,k) for e,k in zip(es,ks)])
    adj = [[] for _ in T]
    for e,(a,b) in enumerate(inc):
        adj[a].append((b,e))
        adj[b].append((a,e))
    A = [sorted(b for b,e in row) for row in adj]

    # XOR zero on a dual face iff the counts of labels 1 and 2 both
    # have its length parity (then the count of label 3 does too).
    top = 3*len(E)
    for a,row in enumerate(R):
        for k in (0,1):
            xs = [lit(E[edge(a,b)], k) for b in row]
            p = xs[0]
            for q in xs[1:-1]:
                top += 1
                C.extend(([p,q,-top], [-p,-q,-top], [p,-q,top], [-p,q,top]))
                p = top
            q = xs[-1]
            C.extend(([p,q], [-p,-q]) if len(xs)%2 else ([p,-q], [-p,q]))

    masks, first = {}, None
    with Solver(name="m22", bootstrap_with=C) as S:
        for a in marks:
            es = [E[edge(a,b)] for b in R[a]]
            mask = 0
            for i, singles in enumerate(combinations(range(5), 2)):
                ks = [0]*5
                ks[singles[0]], ks[singles[1]] = 1, 2
                if not S.solve(assumptions=[lit(e,k) for e,k in zip(es,ks)]):
                    continue
                mask |= 1 << i
                pos = set(S.get_model())
                labels = [next(k+1 for k in range(3) if lit(e,k) in pos)
                          for e in range(len(E))]
                c = [None]*len(T)
                c[0] = 0
                queue = [0]
                for x in queue:
                    for y,e in adj[x]:
                        val = c[x] ^ labels[e]
                        if c[y] is None:
                            c[y] = val
                            queue.append(y)
                        assert c[y] == val
                assert len(queue) == len(T)
                for x,row in enumerate(A):
                    seen = {c[y] for y in row}
                    assert c[x] not in seen and len(seen) == 2
                if first is None:
                    first = c
            masks[a] = mask
    assert len({bool(mask) for mask in masks.values()}) == 1
    return masks, A, first

octa = [(4,i,(i+1)%4) for i in range(4)] + [(5,(i+1)%4,i) for i in range(4)]
level = {canonical(rings(octa))}
for n in range(6,14):
    print("triangulations", n, len(level), flush=True)
    if n in (9,10,11,13):
        eligible = zeros = candidates = 0
        marked_hist, graph_min_hist = Counter(), Counter()
        hardest = None
        for code in sorted(level):
            R = decode(code)
            # Audit the sphere triangulation and the absence of separating triangles.
            F = faces_of(R)
            assert len(F) == 2*n-4 and all(len(r) >= 4 for r in R)
            assert sum(len(set(R[a]) & set(R[b])) for a in range(n)
                       for b in R[a] if a < b) == 3*len(F)
            marks = [a for a,r in enumerate(R) if len(r) == 5 and
                     any(len(R[b]) == 5 for b in r)]
            if not marks or not any(len(r) == 4 for r in R):
                continue
            eligible += 1
            masks, A, c = test(R, marks)
            counts = {a:m.bit_count() for a,m in masks.items()}
            marked_hist.update(counts.values())
            a = min(marks, key=lambda x: (counts[x], x))
            graph_min_hist[counts[a]] += 1
            if c is None:
                zeros += 1
                w = unrestricted(A)
                if w is not None:
                    candidates += 1
                if w is not None or zeros <= 2:
                    print("ZERO", n, "rotation", R, "dual_adj", A,
                          "unrestricted", w, flush=True)
            elif hardest is None or counts[a] < hardest[0]:
                hardest = (counts[a], a, masks[a], R, A, c)
        print("RESULT", n, "eligible", eligible, "zero", zeros,
              "counterexamples", candidates, "marked_hist", sorted(marked_hist.items()),
              "graph_min_hist", sorted(graph_min_hist.items()), flush=True)
        if hardest:
            print("MIN_EXAMPLE (count, mark, mask, rotation, dual_adj, colouring)",
                  hardest, flush=True)
    if n < 13:
        level = {child for code in level for child in children(code)}
```
