```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver

def edge(u, v):
    return (min(u, v), max(u, v))

def rim(q):
    return [edge(5*b+i, 5*b+(i+1)%5) for b in range(q) for i in range(5)]

def matching_key(M):
    return tuple(sorted(edge(u, v) for u, v in M))

@lru_cache(None)
def cut_tests(q):
    # In a cubic graph a forest on s >= 3 vertices has boundary
    # 3s-2(s-components) >= 5. Thus for cuts of size <=4 it is exact
    # to require at least three vertices on each shore instead of cycles.
    n = 5*q
    cross = [sum(((x>>i) ^ (x>>((i+1)%5))) & 1 for i in range(5))
             for x in range(32)]
    ports = [(u, v, 1 << (u*n+v)) for u, v in combinations(range(n), 2)
             if u//5 != v//5]
    tests = []
    def visit(b, S, r):
        if b == q:
            if not (3 <= S.bit_count() <= n//2):
                return
            if 2*S.bit_count() == n and S & 1:
                return
            mask = sum(bit for u, v, bit in ports if ((S>>u) ^ (S>>v)) & 1)
            tests.append((mask, 4-r))
            return
        for x in range(32):
            if r+cross[x] <= 4:
                visit(b+1, S | (x << (5*b)), r+cross[x])
    visit(0, 0, 0)
    return tests

def eligible(q, M):
    assert all(u//5 != v//5 for u, v in M)
    bits = sum(1 << (u*5*q+v) for u, v in M)
    return all((bits & mask).bit_count() > k for mask, k in cut_tests(q))

def solve(q, M, ordinary=2, strong=4):
    R = rim(q)
    E = R + list(M)
    p = ordinary + strong
    n = 5*q
    assert len(set(E)) == len(E) and sorted(v for e in M for v in e) == list(range(n))
    inc = [set() for _ in range(n)]
    for i, (u, v) in enumerate(E):
        inc[u].add(i)
        inc[v].add(i)
    line = [(inc[u] | inc[v]) - {i} for i, (u, v) in enumerate(E)]
    def X(i, c):
        return 1+p*i+c
    cnf = []
    for i, neighbors in enumerate(line):
        vs = [X(i, c) for c in range(p)]
        cnf.append(vs)
        cnf.extend([-a, -b] for a, b in combinations(vs, 2))
        within2 = neighbors.union(*(line[j] for j in neighbors))
        for j in sorted(within2):
            if j < i:
                cnf.extend([-X(i,c), -X(j,c)] for c in
                           range(0 if j in neighbors else ordinary, p))
    with Solver(name='g4', bootstrap_with=cnf) as s:
        if not s.solve():
            return None
        pos = set(x for x in s.get_model() if x > 0)
    C = [next(c for c in range(p) if X(i,c) in pos) for i in range(len(E))]
    verify(E, C, ordinary, p)
    return C

def verify(E, C, ordinary=2, p=6):
    assert len(C) == len(E) and all(0 <= c < p for c in C)
    for c in range(p):
        F = {e for e, a in zip(E, C) if a == c}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= ordinary:
            assert {e for e in E if all(v in U for v in e)} == F

def profile(q, M, C):
    n = 5*q
    mc = [-1]*n
    strong = [0]*n
    for (u,v), c in zip(rim(q)+list(M), C):
        if c >= 2:
            strong[u] |= 1<<c
            strong[v] |= 1<<c
    for (u,v), c in zip(M, C[n:]):
        mc[u] = mc[v] = c
    ok = 0
    for u,v in combinations(range(n),2):
        c = mc[u]
        if u//5 != v//5 and c == mc[v] and not (strong[u] & strong[v] & ~(1<<c)):
            ok |= 1 << (u*n+v)
    return ok, mc, C[:n]

def word(C):
    return ''.join(map(str,C))

def search(q, weighted):
    n = 5*q
    profiles = []
    counts = Counter()
    types = Counter()
    for M, weight in weighted:
        counts['represented'] += weight
        if not eligible(q, M):
            counts['rejected'] += weight
            continue
        counts['eligible_reps'] += 1
        counts['eligible_weight'] += weight
        bits = sum(1 << (u*n+v) for u,v in M)
        for mask, mc, rc in profiles:
            if not bits & ~mask:
                C = rc + [mc[u] for u,v in M]
                verify(rim(q)+list(M), C)
                counts['profile_hits'] += 1
                break
        else:
            C = solve(q,M)
            if C is None:
                print("APPARENT FAILURE; NOT CERTIFIED", q, "rim", rim(q), "matching", M, flush=True)
                raise SystemExit
            profiles.append(profile(q,M,C))
            counts['six_color_solves'] += 1
        # Diagnostic: distinguish graphs already covered by the class-I result.
        cls = 'II' if solve(q,M,3,0) is None else 'I'
        types[cls] += weight
        if counts['eligible_reps'] == 1 or (cls == 'II' and types[cls] == weight):
            print("witness", q, cls, "M", M, "rim_then_matching", word(C), flush=True)
    print("q", q, "counts", dict(counts), "class_weights", dict(types), flush=True)

P = matching_key((i, 5+(2*i)%5) for i in range(5))
assert eligible(2,P)
C = solve(2,P)
assert C is not None
print("Petersen control", P, word(C), flush=True)
search(2, ((matching_key((i,5+j) for i,j in enumerate(p)), 1)
           for p in permutations(range(5))))

# No intra-pentagon matching edge is eligible: a non-rim chord makes a
# triangle with boundary three. For four pentagons write m_ij for the
# number of joins between blocks. The degree-five equations force equal
# opposite multiplicities. The cut around two blocks forces m_ij <= 2.
# Thus the three opposite multiplicities are 2,2,1. Fix the two doubled
# directions around a square. Slots 0,1 point clockwise, 2,3 point
# counterclockwise, and slot 4 points across the diagonal.
def canonical_cycle(p):
    p = tuple(p)
    return min(a[i:]+a[:i] for a in (p,p[::-1]) for i in range(5))
orders = sorted({canonical_cycle(p) for p in permutations(range(5))})
idx = {p:i for i,p in enumerate(orders)}
def local_map(perm):
    return [idx[canonical_cycle(tuple(perm[x] for x in p))] for p in orders]
cw = local_map([1,0,2,3,4])
ccw = local_map([0,1,3,2,4])
flip = local_map([2,3,0,1,4])

def neighbors(t):
    yield t[1:]+t[:1]
    yield tuple(flip[t[(-i)%4]] for i in range(4))
    for i in range(4):
        a = list(t)
        a[i] = cw[a[i]]
        a[(i+1)%4] = ccw[a[(i+1)%4]]
        yield tuple(a)

def four():
    seen = set()
    for t in product(range(len(orders)),repeat=4):
        if t in seen:
            continue
        seen.add(t)
        todo = [t]
        size = 0
        while todo:
            z = todo.pop()
            size += 1
            for y in neighbors(z):
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        def v(b, slot):
            return 5*b + orders[t[b]].index(slot)
        M = [(v(b,k), v((b+1)%4,2+k)) for b in range(4) for k in (0,1)]
        M += [(v(b,4),v(b+2,4)) for b in (0,1)]
        yield matching_key(M), size
    assert len(seen) == 12**4

search(4, four())
```
