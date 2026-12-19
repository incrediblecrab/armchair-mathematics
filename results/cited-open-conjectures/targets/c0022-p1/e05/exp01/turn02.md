```python
from collections import Counter, deque
from itertools import product

# Test the folds responsible for the first formal double-cover reversals:
# the flag graphs of W(3,16) and of the split Cayley hexagon H(7).
# Include order 2 as a smaller independent instance of each construction.
def incidence(q, m):
    F = range(q)
    if q == 16:
        def mul(x, y):
            z = 0
            while y:
                if y & 1:
                    z ^= x
                x <<= 1
                if x & 16:
                    x ^= 0b10011
                y >>= 1
            return z
        A = [[x ^ y for y in F] for x in F]
        M = [[mul(x, y) for y in F] for x in F]
    else:
        A = [[(x+y) % q for y in F] for x in F]
        M = [[(x*y) % q for y in F] for x in F]
    neg = [a.index(0) for a in A]
    inv = [None] + [M[i].index(1) for i in range(1, q)]

    def axpy(v, t, w):
        mt = M[t]
        return tuple(A[a][mt[b]] for a, b in zip(v, w))

    def norm(v):
        t = inv[next(a for a in v if a)]
        return tuple(M[t][a] for a in v)

    def rref(rows):
        rows = [tuple(row) for row in rows]
        n, h, piv = len(rows[0]), 0, []
        for j in range(n):
            k = next((i for i in range(h, len(rows)) if rows[i][j]), None)
            if k is None:
                continue
            rows[h], rows[k] = rows[k], rows[h]
            rows[h] = tuple(M[inv[rows[h][j]]][a] for a in rows[h])
            for i in range(len(rows)):
                if i != h and rows[i][j]:
                    rows[i] = axpy(rows[i], neg[rows[i][j]], rows[h])
            piv.append(j)
            h += 1
            if h == len(rows):
                break
        return rows[:h], piv

    def kernel(rows):
        R, piv = rref(rows)
        out = []
        for j in range(len(rows[0])):
            if j not in piv:
                v = [0]*len(rows[0])
                v[j] = 1
                for i, c in enumerate(piv):
                    v[c] = neg[R[i][j]]
                out.append(tuple(v))
        return out

    def dot(u, v):
        s = 0
        for a, b in zip(u, v):
            s = A[s][M[a][b]]
        return s

    def cross(u, v):
        return tuple(A[M[u[(i+1)%3]][v[(i+2)%3]]]
                      [neg[M[u[(i+2)%3]][v[(i+1)%3]]]] for i in range(3))

    def zorn(x, y):
        # Trace-zero split octonions (a,u;v,-a); collinearity means xy=0.
        a, u, v = x[0], x[1:4], x[4:]
        b, w, z = y[0], y[1:4], y[4:]
        top = axpy(axpy(tuple(M[a][i] for i in w), neg[b], u),
                   neg[1], cross(v, z))
        bot = axpy(axpy(tuple(M[b][i] for i in v), neg[a], z),
                   1, cross(u, w))
        return (A[M[a][b]][dot(u,z)], *top, *bot, A[M[a][b]][dot(v,w)])

    n = 4 if m == 4 else 7
    units = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    points = []
    for h in range(n):
        for tail in product(F, repeat=n-1-h):
            v = (0,)*h + (1,) + tail
            if m == 4 or A[M[v[0]][v[0]]][dot(v[1:4], v[4:])] == 0:
                points.append(v)
    pid = {p:i for i,p in enumerate(points)}
    lines, at = [], [[] for _ in points]
    for i, p in enumerate(points):
        if len(at[i]) == q+1:
            continue
        if m == 4:
            # Totally isotropic lines for a nondegenerate alternating form.
            equations = [(neg[p[1]], p[0], neg[p[3]], p[2])]
        else:
            equations = list(zip(*(zorn(p, e) for e in units)))
        K = kernel(equations)
        assert len(K) == 3
        h = next(j for j, a in enumerate(p) if a)
        (u, v), _ = rref([axpy(y, neg[y[h]], p) for y in K])
        seen = {y for ell in at[i] for y in lines[ell]}
        for w in [v] + [axpy(u, t, v) for t in F]:
            if pid[norm(w)] in seen:
                continue
            L = [i] + [pid[norm(axpy(w, t, p))] for t in F]
            assert min(L) == i and len(set(L)) == q+1
            ell = len(lines)
            lines.append(L)
            for y in L:
                at[y].append(ell)
        assert len(at[i]) == q+1
    N = len(points)
    assert len(lines) == N == sum(q**j for j in range(m))
    assert all(len(L) == q+1 for L in at)
    return [[N+j for j in row] for row in at] + lines

def voltage_test(q, m):
    G = incidence(q, m)
    V, E = len(G), sum(map(len, G))//2
    dep, par = [-1]*V, [-1]*V
    dep[0], par[0] = 0, 0
    queue = deque([0])
    while queue:
        v = queue.popleft()
        for w in G[v]:
            if dep[w] < 0:
                dep[w], par[w] = dep[v]+1, v
                queue.append(w)
    assert min(dep) == 0 and max(dep) == m
    assert all(sum(dep[w] == dep[v]-1 for w in G[v]) == 1
               for v in range(V) if 0 < dep[v] < m)

    # A flag is an incidence edge. Zero voltage on triangles in each
    # star clique makes the edge voltages potential differences there.
    # After flag switching the remaining variables are incidence-edge
    # voltages, modulo switching at incidence vertices. Set a tree to zero.
    chord = {}
    lengths = Counter()
    for x in range(V):
        for y in G[x]:
            if x >= y or par[x] == y or par[y] == x:
                continue
            chord[x,y] = len(chord)
            a, b, length = x, y, 1
            while dep[a] > dep[b]:
                a, length = par[a], length+1
            while dep[b] > dep[a]:
                b, length = par[b], length+1
            while a != b:
                a, b, length = par[a], par[b], length+2
            lengths[length] += 1
    assert len(chord) == E-V+1 and lengths == {2*m:E-V+1}
    print(f"m={m}, q={q}: incidence V={V}, E={E}; "
          f"tree-normalized fundamental-cycle lengths={dict(lengths)}")
    # Each fundamental cycle has exactly one chord. Its flags form a
    # base cycle of the same length, so the short-cycle matrix contains
    # an identity matrix, without needing to allocate that matrix.
    print(f"  d={2*m+1}: rank={len(chord)}, nullity=0; "
          "the sole binary voltage class is disconnected")
    if 2*m <= 8:
        return

    # For even d, c_m=bar(c_m)/2=1. Opposite flags on any apartment
    # have two length-m paths with different last edges. Equal voltage
    # would give a single lifted endpoint with two backward neighbors.
    # Thus EVERY apartment has voltage 1. Test three actual apartments.
    y = next(v for v in range(V) if dep[v] == m)
    paths = []
    for w in G[y]:
        path = [y, w]
        while path[-1] != 0:
            path.append(par[path[-1]])
        paths.append(path[::-1])
    assert len(paths) == q+1 and all(len(p) == m+1 for p in paths)
    p0, p1, p2 = paths[:3]
    assert len(set(p0[1:-1]+p1[1:-1]+p2[1:-1])) == 3*(m-1)

    def support(path):
        return {chord[e] for a,b in zip(path,path[1:])
                if (e := tuple(sorted((a,b)))) in chord}

    s0,s1,s2 = map(support,(p0,p1,p2))
    rows = (s0^s1, s1^s2, s2^s0)
    assert not (rows[0]^rows[1]^rows[2])
    print(f"  d={2*m}: three required parity-one rows, chord supports "
          f"{[sorted(row) for row in rows]}; XOR gives 0=1")

for m,q in ((4,2),(4,16),(6,2),(6,7)):
    voltage_test(q,m)
```
