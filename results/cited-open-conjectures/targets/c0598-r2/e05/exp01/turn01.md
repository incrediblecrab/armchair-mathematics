```python
from itertools import combinations
from functools import reduce
from operator import xor

def edge(u, v):
    return (u, v) if u < v else (v, u)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def cycle_edges(c):
    return [edge(c[i-1], c[i]) for i in range(len(c))]

def induced_cycles(B, k):
    for vs in combinations(range(len(B)), k):
        U = set(vs)
        nbr = {v: B[v] & U for v in vs}
        if any(len(ns) != 2 for ns in nbr.values()):
            continue
        c = [vs[0], min(nbr[vs[0]])]
        while True:
            w, = nbr[c[-1]] - {c[-2]}
            if w == c[0]:
                break
            c.append(w)
        if len(c) == k:
            yield tuple(c)

def path6(A):
    def dfs(p, available):
        if len(p) == 6:
            return p
        u = p[-1]
        for v in bits(A[u] & available):
            ans = dfs(p + (v,), available & ~A[u])
            if ans is not None:
                return ans
    full = (1 << len(A)) - 1
    for v in range(len(A)):
        ans = dfs((v,), full ^ (1 << v))
        if ans is not None:
            assert len(set(ans)) == 6
            assert all(bool(A[ans[i]] & (1 << ans[j])) == (j == i+1)
                       for i, j in combinations(range(6), 2))
            return ans

def connected(A):
    seen = frontier = 1
    while frontier:
        frontier = reduce(int.__or__, (A[v] for v in bits(frontier)), 0) & ~seen
        seen |= frontier
    return seen.bit_count() == len(A)

def test(m, j):
    n = 2*m
    Q = [set() for _ in range(n)]
    for i in range(m):
        for u, v in [(i, (i+1) % m), (i, m+i), (m+i, m+(i+j) % m)]:
            Q[u].add(v)
            Q[v].add(u)
    assert all(len(ns) == 3 for ns in Q)
    tri = next(((u,v,w) for u,v,w in combinations(range(n), 3)
                if v in Q[u] and w in Q[v] and u in Q[w]), None)
    if tri is not None:
        print((m,j), "SKIP: Q triangle", tri)
        return

    B = [set(range(n)) - {u} - Q[u] for u in range(n)]
    E = [(u,v) for u,v in combinations(range(n), 2) if v in B[u]]
    parent = list(range(n))
    def root(u):
        while parent[u] != u:
            u = parent[u]
        return u
    cotree = []
    for u,v in E:
        a,b = root(u),root(v)
        if a != b:
            parent[a] = b
        else:
            cotree.append((u,v))
    h = len(cotree)
    assert h == len(E)-n+1
    col = {e: 1 << i for i,e in enumerate(cotree)}
    holes = [list(induced_cycles(B,k)) for k in (4,5,6)]
    constraints = [(c,0) for family in holes for c in family]
    constraints += [(tuple(sorted(Q[u])),1) for u in range(n)]
    rows = [(sum(col.get(e,0) for e in cycle_edges(c)), b) for c,b in constraints]

    piv = {}
    conflict = None
    for i,(r,b) in enumerate(rows):
        src = 1 << i
        while r:
            p = r.bit_length()-1
            if p not in piv:
                piv[p] = (r,b,src)
                break
            v,t,z = piv[p]
            r,b,src = r^v,b^t,src^z
        if not r and b and (conflict is None or src.bit_count() < conflict.bit_count()):
            conflict = src
    print((m,j), "variables", h, "holes C4/C5/C6", tuple(map(len,holes)),
          "odd rows", n, "rank", len(piv), end="; ")
    if conflict is not None:
        cert = [constraints[i] for i in bits(conflict)]
        odd_edges = set()
        for c,_ in cert:
            odd_edges.symmetric_difference_update(cycle_edges(c))
        assert not odd_edges and sum(b for _,b in cert) % 2 == 1
        print("INCONSISTENT; XOR-to-0=1 certificate (cycles; only triangles are odd):",
              [c for c,_ in cert])
        return

    free = sorted(set(range(h)) - piv.keys())
    def solve(s, homogeneous=False):
        for p,(r,b,_) in sorted(piv.items()):
            if ((s & r).bit_count() & 1) ^ (0 if homogeneous else b):
                s |= 1 << p
        return s
    s0 = solve(0)
    basis = [solve(1 << p, True) for p in free]
    d = len(free)
    if d <= 12:
        signs = [s0]
        for z in basis:
            signs += [s ^ z for s in signs]
    else:
        signs = [s0] + [s0 ^ z for z in basis[:2]]
    assert len(signs) == len(set(signs))
    disconnected = rejected = 0
    survivors, examples = [], []
    for s in signs:
        assert all((s & r).bit_count() % 2 == b for r,b in rows)
        A = [0]*(2*n)
        for u,v in E:
            t = int(bool(s & col.get((u,v),0)))
            for b in (0,1):
                x,y = 2*u+b, 2*v+(b^t)
                A[x] |= 1 << y
                A[y] |= 1 << x
        is_connected = connected(A)
        disconnected += not is_connected
        p = path6(A)
        if p is not None:
            rejected += 1
            if len(examples) < (3 if d > 12 else 1):
                examples.append((hex(s),p))
        elif is_connected:
            survivors.append(hex(s))
    print("CONSISTENT; nullity", d, "tested/total", (len(signs),1<<d),
          "disconnected", disconnected, "actual P6", rejected,
          "P6 witnesses (sign mask, lifted path)", examples,
          "connected P6-free sign masks", survivors, flush=True)

print("a_i=i, b_i=m+i; lift (u,b)=2*u+b. Sign bits: lexicographic base edges"
      " outside the lexicographic Kruskal tree, least significant first.")
for m in (6,7,8):
    for j in range(1,(m+1)//2):
        test(m,j)
```
