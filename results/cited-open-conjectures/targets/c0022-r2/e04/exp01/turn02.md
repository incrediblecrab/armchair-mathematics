```python
import numpy as np
import sympy as sp
from collections import Counter

x = sp.symbols("x")

def rref(G, q):
    R = np.asarray(G, dtype=np.int64).copy() % q
    piv = []
    for j in range(R.shape[1]):
        i = len(piv)
        nz = np.flatnonzero(R[i:, j])
        if not len(nz):
            continue
        t = i + nz[0]
        R[[i, t]] = R[[t, i]]
        R[i] = R[i] * pow(int(R[i, j]), -1, q) % q
        v = R[:, j].copy()
        v[i] = 0
        R = (R - v[:, None] * R[i]) % q
        piv.append(j)
    return R[:len(piv)], piv

def digits(q, m):
    return np.arange(q**m)[:, None] // (q**np.arange(m)) % q

def extended_golay(q):
    n = {2: 23, 3: 11}[q]
    if q == 2:
        g = [(0xae3 >> j) & 1 for j in range(12)]
    else:
        factors = sp.Poly(x**n - 1, x, modulus=q).factor_list()[1]
        f = next(f for f, m in factors if f.degree() == 5)
        g = [int(f.nth(j)) % q for j in range(6)]
    G = np.zeros((n-len(g)+1, n), dtype=np.int64)
    for i in range(len(G)):
        G[i, i:i+len(g)] = g
    # Coordinate 0 is the extension coordinate; 1,...,n are cyclic positions.
    G = np.column_stack((-G.sum(axis=1) % q, G))
    G, piv = rref(G, q)
    W = digits(q, len(G)) @ G % q
    enum = Counter(map(int, np.count_nonzero(W, axis=1)))
    expected = ({0:1, 8:759, 12:2576, 16:759, 24:1} if q == 2 else
                {0:1, 6:264, 9:440, 12:24})
    assert enum == expected
    print("GOLAY", q, "generator coefficients low first", g, flush=True)
    return G

def coset_array(G, q):
    R, piv = rref(G, q)
    n = R.shape[1]
    free = [j for j in range(n) if j not in piv]
    m = len(free)
    unit = np.zeros((n, m), dtype=np.int64)
    unit[free] = np.eye(m, dtype=np.int64)
    unit[piv] = -R[:, free] % q
    gens = np.unique(np.concatenate([(t*unit) % q for t in range(1, q)]), axis=0)
    assert len(gens) == n*(q-1) and np.all(gens.any(axis=1))
    words = digits(q, m)
    powers = q**np.arange(m)
    N = np.column_stack([((words + g) % q) @ powers for g in gens])
    dist = np.full(len(words), -1, dtype=int)
    dist[0] = 0
    front = np.array([0])
    D = 0
    while True:
        nxt = np.unique(N[front].ravel())
        front = nxt[dist[nxt] == -1]
        if not len(front):
            break
        D += 1
        dist[front] = D
    assert np.all(dist >= 0)
    if D < 5:
        return D, None, "small"
    b, c = [], []
    nd = dist[N]
    for h in range(D+1):
        sphere = nd[dist == h]
        signatures = np.unique(np.stack(((sphere == h-1).sum(axis=1),
                                          (sphere == h+1).sum(axis=1)), axis=1), axis=0)
        if len(signatures) != 1:
            return D, None, ("not DR", h, signatures[:2].tolist())
        ci, bi = map(int, signatures[0])
        if h: c.append(ci)
        if h < D: b.append(bi)
    # Translations carry the verified partition about 0 to every basepoint.
    return D, (b, c), len(words)

def test_relations(b, c):
    d = len(b)
    B = sp.zeros(d+1)
    for h in range(d+1):
        l = c[h-1] if h else 0
        r = b[h] if h < d else 0
        B[h,h] = b[0]-l-r
        if h: B[h,h-1] = l
        if h < d: B[h,h+1] = r
    M = [sp.eye(d+1), B]
    for h in range(1,d):
        M.append((B*M[h] - B[h,h]*M[h] - b[h-1]*M[h-1])/c[h])
    assert sum(M, sp.zeros(d+1)) == sp.ones(d+1, 1)*sp.Matrix([sum(J.row(0)) for J in M]).T
    for j,J in enumerate(M[1:], 1):
        assert all(v.is_Integer and v >= 0 for v in J)
        groups = [(0,)]
        unseen = set(range(1, d+1))
        while unseen:
            nxt = tuple(sorted(t for t in unseen if any(J[h,t] for h in groups[-1])))
            if not nxt: break
            groups.append(nxt)
            unseen.difference_update(nxt)
        if unseen:
            yield j, "disconnected", None
            continue
        rows = [{tuple(sum(J[h,t] for t in goal) for goal in groups) for h in group}
                for group in groups]
        if any(len(row) != 1 for row in rows):
            yield j, "not DR", None
            continue
        D = len(groups)-1
        if D < 5:
            yield j, "small DR", D
            continue
        A = sp.Matrix([next(iter(row)) for row in rows])
        # These translation graphs have exponent 2 or 3; verify rather than
        # assume that every eigenvalue of the new layer matrix is integral.
        roots = sp.Poly(A.charpoly(x).as_expr(), x).ground_roots()
        assert len(roots) == D+1 and all(r.is_Integer and m==1 for r,m in roots.items())
        roots = sorted(roots, reverse=True)
        theta = roots[1]
        assert roots[0] == sum(A.row(0))
        u = [sp.Integer(1)]
        for h in range(D):
            prev = A[h,h-1]*u[h-1] if h else 0
            u.append(((theta-A[h,h])*u[h]-prev)/A[h,h+1])
        assert (theta-A[D,D])*u[D] == A[D,D-1]*u[D-1]
        assert all(u[i-1] > u[i] for i in range(1,D+1))
        I = list(range(D//2+1, D+1))
        T = [i*i*(1-u[1])/(1-u[i]) for i in I]
        signs = [(i, *(sp.sign(i*i*(1-u[e])-e*e*(1-u[i])) for e in (D-1,D)))
                 for i in I[:-2]]
        hits = [i for i,a,z in signs if a==z==1]
        yield j, "eligible DR", (groups, roots, T, signs, hits)

total = Counter()
for q in (2,3):
    G = extended_golay(q)
    for ns in range(4):
        for npunc in range(4-ns):
            # Shorten on the first ns coordinates; puncture the next npunc.
            H = G[~G[:, :ns].any(axis=1), ns+npunc:]
            D, array, detail = coset_array(H, q)
            label = (q, ns, npunc)
            print("source (alphabet,shorten,puncture)", label, "diameter", D,
                  "array", array, "detail", detail, flush=True)
            if array is not None:
                for j, status, result in test_relations(*array):
                    total[status] += 1
                    print("  j", j, status, result, flush=True)
print("relation totals for verified sources of diameter >=5:", dict(total))
```
