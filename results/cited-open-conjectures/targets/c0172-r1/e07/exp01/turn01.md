```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
from time import monotonic

start = monotonic()
pairs = tuple(combinations(range(4), 2))

def embedding(F):
    n = max(map(max, F)) + 1
    rot, rev = [{} for _ in range(n)], [{} for _ in range(n)]
    ef = {}
    for i, (a, b, c) in enumerate(F):
        for x, y, z in ((a,b,c), (b,c,a), (c,a,b)):
            assert y not in rot[x]
            rot[x][y] = z
            rev[x][z] = y
            ef[x,y] = i
    return rot, rev, ef

def rooted_word(u, v, rot):
    label = {u: 1}
    queue = [(u, v)]
    word = bytearray()
    for x, first in queue:
        y = first
        while True:
            if y not in label:
                label[y] = len(queue) + 1
                queue.append((y, x))
            word.append(label[y])
            y = rot[x][y]
            if y == first:
                break
        word.append(0)
    return bytes(word)

def map_key(F, emb, face=None):
    rot, rev, _ = emb
    deg = list(map(len, rot))
    flags = []
    best = None
    for a,b,c in (F if face is None else (F[face],)):
        for u,v,w in ((a,b,c), (b,c,a), (c,a,b)):
            for x,y,r in ((v,w,rot), (w,v,rev)):
                sig = deg[u], deg[x], deg[y]
                if best is None or sig < best:
                    best, flags = sig, []
                if sig == best:
                    flags.append((u,x,r))
    return min(rooted_word(*flag) for flag in flags)

def star(F, removed, n):
    boundary = set()
    for i in removed:
        a,b,c = F[i]
        for x,y in ((a,b),(b,c),(c,a)):
            if (y,x) in boundary:
                boundary.remove((y,x))
            else:
                boundary.add((x,y))
    assert len(boundary) == len(removed) + 2
    return tuple(f for i,f in enumerate(F) if i not in removed) + tuple(
        (x,y,n) for x,y in sorted(boundary))

def children(F):
    rot, _, ef = embedding(F)
    n = len(rot)
    deg = list(map(len, rot))
    for i in range(len(F)):
        yield star(F, (i,), n)
    low = {v for v in range(n) if deg[v] < 4}
    if len(low) <= 2:
        for (u,v), i in ef.items():
            if u < v and low <= {rot[u][v], rot[v][u]}:
                yield star(F, (i,ef[v,u]), n)
    low = {v for v in range(n) if deg[v] < 5}
    if min(deg) >= 4 and len(low) <= 2:
        for v in range(n):
            if deg[v] < 6:
                continue
            for a in rot[v]:
                b = rot[v][a]
                c = rot[v][b]
                d = rot[v][c]
                if low <= {a,d}:
                    yield star(F, (ef[v,a],ef[v,b],ef[v,c]), n)

# Inverse generation removes a minimum-degree vertex (degree 3, 4 or 5).
# The outside chords of its link do not cross, so some link vertex has
# no outside chord and can be the apex of a triangulating fan.
def four_connected(rot):
    N = list(map(set, rot))
    return len(N) >= 5 and min(map(len,N)) >= 4 and all(
        len(N[u] & N[v]) == 2 for u in range(len(N)) for v in N[u] if u < v)

@lru_cache(None)
def mask_columns(m):
    size = 1 << m
    U = (1 << size) - 1
    on = []
    for j in range(m):
        if j < 3:
            data = bytes([(0xaa,0xcc,0xf0)[j]]) * (size//8)
        else:
            width = 1 << (j-3)
            data = (bytes(width) + b'\xff'*width) * (1 << (m-j-1))
        on.append(int.from_bytes(data, 'little'))
    return U, on, [U ^ x for x in on]

def bit_indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def base_solver(F, N):
    n = len(N)
    X = [[4*v+c+1 for c in range(4)] for v in range(n)]
    R = [4*n+1+i for i in range(len(F))]
    D = [R[-1]+1+v for v in range(n)]
    S = Solver(name='g3')
    for row in X:
        S.add_clause(row)
        for a,b in combinations(row,2):
            S.add_clause([-a,-b])
    for flag,f in zip(R,F):
        for u,v in combinations(f,2):
            for c in range(4):
                S.add_clause([-flag,-X[u][c],-X[v][c]])
    for v,nb in enumerate(N):
        assert len(nb) >= 3
        for p in pairs:
            S.add_clause([-D[v]] + [X[u][c] for u in nb for c in p])
    return S,X,R,D

def centered_neighbors(N, bounded, mask):
    A = [set(nb) for nb in N]
    for j in bit_indices(mask):
        f = bounded[j]
        w = len(A)
        A.append(set(f))
        for v in f:
            A[v].add(w)
    return A

def exact_corner_rows(A, outer):
    # Direct centered graph, no interval reduction. Block only a full
    # triple of exact seen sets, so all ways of coloring centers are allowed.
    X = [[4*v+c+1 for c in range(4)] for v in range(len(A))]
    Q = [[4*len(A)+4*j+c+1 for c in range(4)] for j in range(3)]
    rows = []
    with Solver(name='m22') as S:
        for v,row in enumerate(X):
            S.add_clause(row)
            for x,y in combinations(row,2):
                S.add_clause([-x,-y])
            if v not in outer:
                for p in pairs:
                    S.add_clause([X[u][c] for u in A[v] for c in p])
        for j,v in enumerate(outer):
            S.add_clause([X[v][j]])
            for c,q in enumerate(Q[j]):
                lits = [X[u][c] for u in A[v]]
                S.add_clause([-q]+lits)
                for x in lits:
                    S.add_clause([q,-x])
        while S.solve():
            model = set(S.get_model())
            rows.append(tuple(sum(1<<c for c,q in enumerate(qs) if q in model)
                              for qs in Q))
            S.add_clause([-q if q in model else q for qs in Q for q in qs])
    return tuple(sorted(rows))

def independent_cap_test(A, outer):
    A = [set(nb) for nb in A]
    cap = len(A)
    A.append(set(outer))
    for v in outer:
        A[v].add(cap)
    # Three or more colors iff both binary coordinates and their XOR
    # are all nonconstant. No outer colors or properness are imposed.
    with Solver(name='g4') as S:
        for v in range(len(A)):
            x,y,z = 3*v+1,3*v+2,3*v+3
            for clause in ([-x,-y,-z],[x,y,-z],[x,-y,z],[-x,y,z]):
                S.add_clause(clause)
        for nb in A:
            assert len(nb) >= 3
            for j in (1,2,3):
                col = [3*u+j for u in nb]
                S.add_clause(col)
                S.add_clause([-x for x in col])
        sat = S.solve()
    return sat, tuple((v,u) for v,nb in enumerate(A) for u in sorted(nb) if v<u)

def test_root(F, N, i, solver_data):
    S,X,R,D = solver_data
    outer = F[i]
    n = len(N)
    ids = [k for k in range(len(F)) if k != i]
    bounded = [F[k] for k in ids]
    m = len(ids)
    U,on,off = mask_columns(m)
    hit = [0]*n
    for j,f in enumerate(bounded):
        for v in f:
            hit[v] |= on[j]
    pin = [X[v][j] for j,v in enumerate(outer)]
    allR = (1<<len(F))-1
    allD = (1<<n)-1

    def attempt(r,d):
        assumptions = pin + [R[k] for k in bit_indices(r)] + [D[v] for v in bit_indices(d)]
        if not S.solve(assumptions=assumptions):
            return None
        model = set(S.get_model())
        colors = tuple(next(c for c,x in enumerate(row) if x in model) for row in X)
        assert tuple(colors[v] for v in outer) == (0,1,2)
        rr = sum(1<<k for k,f in enumerate(F) if len({colors[v] for v in f}) == 3)
        dd = sum(1<<v for v,nb in enumerate(N)
                 if len({colors[u] for u in nb}) >= min(3,len(nb)))
        assert (r & rr, d & dd) == (r,d)
        return rr,dd,colors

    left = U
    witnesses = failures = 0
    sample = []
    while left:
        full = (1<<m)-1
        mask = full if witnesses and left.bit_length() == full+1 else (left & -left).bit_length()-1
        needR,needD = 1<<i,allD
        for j in bit_indices(mask):
            needR |= 1<<ids[j]
            for v in bounded[j]:
                needD &= ~(1<<v)
        w = attempt(allR,needD)
        if w is None and needR != allR:
            w = attempt(needR,needD)
        if w is None:
            failures += 1
            A = centered_neighbors(N,bounded,mask)
            rows = exact_corner_rows(A,outer)
            assert all(any(s.bit_count()<3 for s in row) for row in rows)
            print("FULL_FAIL", "F", F, "outer_index", i, "bounded_mask", mask,
                  "corner_rows", rows, flush=True)
            if not rows:
                sat,edges = independent_cap_test(A,outer)
                print("CAP", "edges", edges, "independent_SAT", sat, flush=True)
                assert not sat
                raise SystemExit
            left ^= 1<<mask
            continue

        # Enlarge the certificate without losing any already witnessed
        # rainbow faces or satisfied vertices.
        for k in bit_indices(allR ^ w[0]):
            if not (w[0]>>k)&1:
                better = attempt(w[0] | (1<<k), w[1])
                if better is not None:
                    w = better
        for v in bit_indices(allD ^ w[1]):
            if not (w[1]>>v)&1:
                better = attempt(w[0], w[1] | (1<<v))
                if better is not None:
                    w = better
        rr,dd,colors = w
        ok = U
        for j,k in enumerate(ids):
            if not (rr>>k)&1:
                ok &= off[j]
        for v in bit_indices(allD ^ dd):
            ok &= hit[v]
        assert (ok >> mask)&1
        if n == 6:
            sample.append((colors, (ok & left).bit_count()))
        left &= ~ok
        witnesses += 1
    if sample:
        print("OCTAHEDRON", "faces", F, "outer_index", i,
              "base_colorings_and_new_masks", sample, flush=True)
    return witnesses,failures

level = [((0,1,2),(0,3,1),(0,2,3),(1,3,2))]
known_simple = {4:1,5:1,6:2,7:5,8:14,9:50,10:233,11:1249,12:7595}
total = Counter()
for n in range(4,13):
    assert len(level) == known_simple[n], (n,len(level))
    stats = Counter()
    for F in level:
        emb = embedding(F)
        if not four_connected(emb[0]):
            continue
        stats['bases'] += 1
        N = [tuple(nb) for nb in emb[0]]
        data = base_solver(F,N)
        orbits = set()
        for i in range(len(F)):
            key = map_key(F,emb,i)
            if key in orbits:
                continue
            orbits.add(key)
            w,fail = test_root(F,N,i,data)
            stats['roots'] += 1
            stats['masks'] += 1 << (len(F)-1)
            stats['witnesses'] += w
            stats['one_witness_roots'] += int(w==1 and fail==0)
            stats['max_witnesses'] = max(stats['max_witnesses'],w)
            stats['full_fail'] += fail
        data[0].delete()
    print("ORDER",n,"simple",len(level),dict(stats),"seconds",round(monotonic()-start,2),flush=True)
    for k,v in stats.items():
        if k == 'max_witnesses':
            total[k] = max(total[k],v)
        else:
            total[k] += v
    if n < 12:
        nxt = {}
        for F in level:
            for H in children(F):
                key = map_key(H,embedding(H))
                if key not in nxt:
                    nxt[key] = H
        level = list(nxt.values())
print("TOTAL",dict(total),flush=True)
```
