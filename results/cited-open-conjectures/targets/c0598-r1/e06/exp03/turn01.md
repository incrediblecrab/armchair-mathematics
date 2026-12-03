```python
from itertools import combinations
from functools import reduce
from operator import or_
from random import Random
from time import monotonic

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b

def union(rows, bits):
    return reduce(or_, (rows[i] for i in indices(bits)), 0)

def covers(rows, target, centers, first, seed):
    if target & ~union(rows, centers):
        return "NO", ()
    pool = list(indices(centers))
    rng = Random(seed)
    for trial in range(32):
        if trial:
            rng.shuffle(pool)
        chosen = [] if first is None else [first]
        left = target if first is None else target & ~rows[first]
        while left and len(chosen) < 5:
            j = max(pool, key=lambda i: (left & rows[i]).bit_count())
            chosen.append(j)
            left &= ~rows[j]
        if not left:
            assert len(chosen) <= 5 and all(centers >> i & 1 for i in chosen)
            assert target & ~reduce(or_, (rows[i] for i in chosen), 0) == 0
            return "YES", tuple(chosen)
    return "UNKNOWN", ()

for a in (4, 5):
    witnesses = []
    for n in range(2*a, 2*a+3):
        U = (1 << n) - 1
        V = [sum(1 << i for i in s) for s in combinations(range(n), a)]
        m = len(V)
        full = (1 << m) - 1
        one = [1 << i for i in range(m)]
        rel = [[0]*m for _ in range(a)]
        for i, x in enumerate(V):
            for j in range(i):
                t = (x & V[j]).bit_count()
                rel[t][i] |= one[j]
                rel[t][j] |= one[i]

        # In a cell, any choice of s ground elements is equivalent to its first s.
        col = [sum(one[i] for i, x in enumerate(V) if x >> j & 1) for j in range(n)]
        canonical = [full]*(U+1)
        for cell in range(1, U+1):
            hi = cell.bit_length()-1
            rest = cell ^ (1 << hi)
            if rest:
                lo = rest.bit_length()-1
                canonical[cell] = canonical[rest] & ~(col[hi] & ~col[lo])

        def induced8(adj, closed, deadline):
            nodes = 0
            def walk(path, avail, cells):
                nonlocal nodes
                nodes += 1
                if nodes % 2048 == 0 and monotonic() > deadline:
                    raise TimeoutError
                last = path[-1]
                cand = avail & adj[last]
                if not cand:
                    return None
                if len(path) == 7:
                    return path + (next(indices(cand)),)
                future = avail & ~closed[last]
                if future.bit_count() < 7-len(path):
                    return None
                for cell in cells:
                    cand &= canonical[cell]
                for j in indices(cand):
                    x = V[j]
                    parts = tuple(z for c in cells for z in (c & x, c & ~x) if z)
                    w = walk(path+(j,), future, parts)
                    if w is not None:
                        return w
                return None
            try:
                w = walk((0,), full, (V[0], U ^ V[0]))
            except TimeoutError:
                return "UNKNOWN", None, nodes
            return ("FREE" if w is None else "PATH"), w, nodes

        disconnected, paths, unknown, free = [], [], [], {}
        for T in range(1 << a):
            adj = [reduce(or_, (rel[t][i] for t in indices(T)), 0) for i in range(m)]
            closed = [v | b for v, b in zip(adj, one)]
            seen = front = 1
            while front:
                front = union(adj, front) & ~seen
                seen |= front
            if seen != full:
                disconnected.append(T)
                continue
            if any(T & e == e and not T & f for e, f, _ in witnesses):
                paths.append(T)
                continue

            status, w, nodes = induced8(adj, closed, monotonic()+1.4)
            if status == "UNKNOWN":
                unknown.append(T)
                continue
            if status == "PATH":
                x = tuple(V[i] for i in w)
                assert len(set(x)) == 8
                e = f = 0
                for i, j in combinations(range(8), 2):
                    bit = 1 << (x[i] & x[j]).bit_count()
                    if j == i+1:
                        e |= bit
                    else:
                        f |= bit
                assert T & e == e and not T & f
                witnesses.append((e, f, x))
                paths.append(T)
                continue

            safe = full & ~closed[0]
            eligible = union(closed, safe)
            g, D = covers(closed, full, full, 0, T)
            h, L = covers(closed, closed[0], eligible, None, T)
            if h == "YES":
                assert all(closed[j] & safe for j in L)
            free[T] = (nodes, g, tuple(V[i] for i in D), h, tuple(V[i] for i in L))

        print(f"a={a} n={n} |V|={m} disconnected={disconnected} PATH={len(paths)} "
              f"path_unknown={unknown} FREE={list(free)}", flush=True)
        for T, (nodes, g, D, h, L) in free.items():
            smaller = [s for s in free if s != T and s & T == s and free[s][1] == "YES"]
            print(f"  Tmask={T} exhausted_nodes={nodes} global={g} "
                  f"{'via mask '+str(min(smaller)) if smaller and g=='YES' else D} "
                  f"local={h} {L}", flush=True)
        assert len(disconnected)+len(paths)+len(unknown)+len(free) == 1 << a
    print(f"a={a} distinct verified P8 witnesses used={len(witnesses)}", flush=True)
```
