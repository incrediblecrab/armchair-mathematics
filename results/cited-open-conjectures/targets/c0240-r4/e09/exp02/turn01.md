```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import reduce
from operator import or_
from math import comb
import base64

n = 23
G = (1 << n) - 1

def supersets(s):
    free = G ^ s
    x = free
    while True:
        yield s | x
        if not x:
            break
        x = (x - 1) & free

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def systems(kind, marks):
    if kind == "majority":
        for five in combinations(marks, 5):
            yield five, tuple(combinations(five, 3))
    else:
        # Nonzero vectors of F_2^3, with lines {a,b,a XOR b}.
        lines = [(a-1, b-1, (a ^ b)-1)
                 for a in range(1, 8) for b in range(a+1, 8) if b < (a ^ b)]
        designs = sorted({tuple(sorted(tuple(sorted(p[i] for i in line))
                                       for line in lines))
                          for p in permutations(range(7))})
        assert len(designs) == 30
        for seven in combinations(marks, 7):
            for d in designs:
                yield seven, tuple(tuple(seven[i] for i in line) for line in d)

def run(B, marks, kind):
    b = sum(1 << i for i in B)
    tr = [((b << i) | (b >> (n-i))) & G for i in range(n)]
    M = defaultdict(int)
    for t, v in enumerate(tr):
        for s in supersets(v):
            M[s] |= 1 << t
    weights = Counter(M.values())
    P = sorted(m for m in weights if m & 1)
    psize = sum(weights[m] for m in P)
    assert psize == 1 << (n-len(B))
    markmask = sum(1 << t for t in marks)
    O = sorted(m for m in weights if not m & 1 and (m & markmask).bit_count() >= 3)
    cones = defaultdict(int)
    for i, m in enumerate(O):
        for line in combinations(indices(m & markmask), 3):
            cones[line] |= 1 << i
    planes = [sum(1 << i for i, m in enumerate(O) if weights[m] >> k & 1)
              for k in range(max((weights[m] for m in O), default=0).bit_length())]
    p1 = weights[1]
    neighbors = [[j for j, p in enumerate(P) if not p & m] for m in O]
    degrees = [sum(weights[P[j]] for j in js) for js in neighbors]
    print(kind, "B", B, "|P|", psize, "principal mask classes", len(P),
          "M={0} capacity", p1, flush=True)

    def maxflow(ids, size):
        import numpy as np
        from scipy.sparse import csr_matrix
        from scipy.sparse.csgraph import maximum_flow, breadth_first_order
        start = 1 + len(ids)
        sink = start + len(P)
        r, c, val = [], [], []
        def edge(u, v, w):
            r.append(u); c.append(v); val.append(w)
        for h, i in enumerate(ids, 1):
            edge(0, h, weights[O[i]])
            for j in neighbors[i]:
                edge(h, start+j, size+1)
        for j, p in enumerate(P):
            edge(start+j, sink, weights[p])
        cap = csr_matrix((np.array(val, dtype=np.int64), (r, c)),
                         shape=(sink+1, sink+1))
        flow = maximum_flow(cap, 0, sink)
        nu = int(flow.flow_value)
        J = set()
        if nu < size:
            residual = cap - flow.flow
            residual.eliminate_zeros()
            assert (residual.data > 0).all()
            reach = set(breadth_first_order(residual, 0, directed=True,
                                            return_predecessors=False))
            J = {O[i] for h, i in enumerate(ids, 1) if h in reach}
        return nu, J

    methods = Counter()
    histogram = Counter()
    largest = None
    for marks_used, lines in systems(kind, marks):
        pool = reduce(or_, (cones[line] for line in lines), 0)
        size = sum(((pool & plane).bit_count() << k) for k, plane in enumerate(planes))
        histogram[size] += 1
        if largest is None or size > largest[0]:
            largest = size, marks_used, lines
        if size <= p1:
            methods["matched_into_M={0}"] += 1
            continue
        ids = list(indices(pool))
        if min(degrees[i] for i in ids) >= size:
            # Even the last individual outsider has an unused principal neighbor.
            methods["matched_by_min_degree"] += 1
            continue
        nu, J = maxflow(ids, size)
        if nu == size:
            methods["matched_by_flow"] += 1
            continue

        keep = J | {p for p in P if all(p & m for m in J)}
        F = {s for s, m in M.items() if m in keep}
        assert len(F) == psize + size - nu > psize
        mins = sorted(s for s in F if all((s ^ (1 << k)) not in F for k in indices(s)))
        assert {u for s in mins for u in supersets(s)} == F
        shifts = bytearray()
        for i, s in enumerate(mins):
            for u in mins[i:]:
                common = M[s] & M[u]
                assert common
                t = (common & -common).bit_length()-1
                assert (s & u & tr[t]) == tr[t]
                shifts.append(t)
        print("WIN", kind, "marks", marks_used, "lines", lines,
              "|O|", size, "nu", nu, "|F|", len(F), "denominator", 1 << n)
        print("J full masks", sorted(J), "minimal member bitmasks", mins)
        print("least witness shifts, upper triangle including diagonal, row-major, base64:",
              base64.b64encode(shifts).decode())
        return True

    count = sum(histogram.values())
    assert count == (comb(22, 5) if kind == "majority" else comb(9, 7)*30)
    assert sum(methods.values()) == count
    print("ALL SATURATED", kind, "pools", count, "methods", dict(methods),
          "min |O|", min(histogram), "max |O|", max(histogram),
          "number attaining max", histogram[max(histogram)],
          "sum |O| = sum nu", sum(k*v for k, v in histogram.items()),
          "optimum in every pool", psize)
    print("first largest (size, marks, generators)", largest, flush=True)
    return False

if not run((*range(7), *range(10, 15)), tuple(range(1, 23)), "majority"):
    run((*range(6), *range(11, 16)), (1, 2, 3, 10, 11, 12, 13, 21, 22), "Fano")
```
