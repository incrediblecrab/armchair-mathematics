```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Enumerate rooted lobes without an external graph generator. Complete the
# neighborhood of one unsaturated vertex at a time. Its missing neighbors
# are either existing unsaturated vertices or indistinguishable new ones.
def canonical(A):
    def refine(P):
        while True:
            masks = [sum(1 << v for v in C) for C in P if len(C) > 0]
            Q = []
            for C in P:
                if len(C) == 1:
                    Q.append(C)
                    continue
                groups = {}
                for v in C:
                    sig = tuple((A[v] & m).bit_count() for m in masks)
                    groups.setdefault(sig, []).append(v)
                Q.extend(groups[s] for s in sorted(groups))
            if len(Q) == len(P):
                return Q
            P = Q

    def rec(P):
        P = refine(P)
        choices = [(len(C), i) for i, C in enumerate(P) if len(C) > 1]
        if not choices:
            order = [C[0] for C in P]
            return tuple(sum(1 << j for j, u in enumerate(order[:i]) if A[v] >> u & 1)
                         for i, v in enumerate(order))
        _, i = min(choices)
        C = P[i]
        best = None
        tried = []
        for v in C:
            if any(not ((A[v] ^ A[u]) & ~((1 << u) | (1 << v))) for u in tried):
                continue
            tried.append(v)
            val = rec(P[:i] + [[v], [u for u in C if u != v]] + P[i+1:])
            if best is None or val < best:
                best = val
        return best

    return rec([[0]] + ([list(range(1, len(A)))] if len(A) > 1 else []))

def lobes(limit, deadline):
    visited = set()
    def visit(A):
        if monotonic() > deadline:
            raise TimeoutError
        key = canonical(A)
        if key in visited:
            return
        visited.add(key)
        free = [3 - (v == 0) - a.bit_count() for v, a in enumerate(A)]
        if not any(free):
            yield A
            return
        v = next(i for i, f in enumerate(free) if f)
        missing = free[v]
        old = [i for i in range(len(A)) if i != v and free[i] and not (A[v] >> i & 1)]
        for k in range(min(missing, len(old)) + 1):
            n1 = len(A) + missing - k
            if n1 > limit:
                continue
            for chosen in combinations(old, k):
                B = list(A) + [0] * (n1-len(A))
                for u in (*chosen, *range(len(A), n1)):
                    B[v] |= 1 << u
                    B[u] |= 1 << v
                yield from visit(tuple(B))
    yield from visit((0,))

def analyze(A):
    E = [(u,v) for v in range(len(A)) for u in range(v) if A[v] >> u & 1]
    E.sort()
    endpoints = [(1<<u) | (1<<v) for u,v in E]
    L = [{j for j,z in enumerate(endpoints) if i != j and z & y}
         for i,y in enumerate(endpoints)]
    L2 = [s.union(*(L[j] for j in s)) - {i} for i,s in enumerate(L)]
    B = [i for i,z in enumerate(endpoints) if z & A[0]]
    def t(i,c):
        return 6*i+c+1
    F = []
    for i in range(len(E)):
        F.append([t(i,c) for c in range(6)])
        F.extend([-t(i,c),-t(i,d)] for c,d in combinations(range(6),2))
        for j in L2[i]:
            if j < i:
                F.extend([-t(i,c),-t(j,c)] for c in range(0 if j in L[i] else 2,6))

    # Local lower bound: color only B, still measuring distances in the full P.
    def local(colors, k):
        if len(colors) == len(B):
            return True
        i = B[len(colors)]
        return any(local(colors+[c], k) for c in range(2+k)
                   if all(d != c or B[h] not in (L[i] if c < 2 else L2[i])
                          for h,d in enumerate(colors)))
    lb = next(k for k in range(1,5) if local([], k))
    with Solver(name="g4", bootstrap_with=F) as S:
        for k in range(lb,5):
            if S.solve(assumptions=[-t(i,c) for i in B for c in range(2+k,6)]):
                pos = set(S.get_model())
                w = [next(c for c in range(6) if t(i,c) in pos) for i in range(len(E))]
                break
        else:
            raise AssertionError(("unrestricted UNSAT", E))
    assert len({w[i] for i in B if w[i]>=2}) == k
    for i,(u,v) in enumerate(E):
        for j,(a,b) in enumerate(E[:i]):
            if w[i] == w[j]:
                assert len({u,v,a,b}) == 4
                if w[i]>=2:
                    assert not ((A[u]|A[v]) & ((1<<a)|(1<<b)))
    return lb,k,E,''.join(map(str,w))

start = monotonic()
for limit in (9,11,13,15):
    hist = Counter()
    reps = {}
    try:
        for A in lobes(limit, start+268):
            if len(A) != limit:
                continue
            lb,k,E,w = analyze(A)
            hist[lb,k] += 1
            reps.setdefault((lb,k),(E,w))
            if k == 4:
                print("FORCED ORDINARY: root 0, lex edges, witness", E,w,flush=True)
                raise SystemExit
    except TimeoutError:
        print("INCOMPLETE order",limit,"partial counts",sorted(hist.items()),flush=True)
        break
    print("EXHAUSTIVE order",limit,"counts by (local minimum, full b)",sorted(hist.items()),
          "seconds",round(monotonic()-start,1),flush=True)
    for key in sorted(reps):
        if key[0] < key[1] or key[1] >= 3:
            print("representative",key,"root 0, lex edges, witness",reps[key],flush=True)
```
