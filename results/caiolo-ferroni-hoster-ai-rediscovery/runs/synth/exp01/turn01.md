```python
import itertools
import time
import numpy as np
from scipy.sparse import csr_matrix

def experiment(q, twoform=False):
    start = time.monotonic()
    name = f"F{q}-" + ("twoform" if twoform else "quadratic")
    g = lambda d: (q**d - 1) // (q - 1)
    I = np.int32

    def chart(p):
        free, size = {}, 1
        for b in range(6):
            if b not in p:
                h = sum(a < b for a in p)
                free[b] = (h, size)
                size *= q**h
        return free, size

    charts = {p: chart(p) for d in range(7)
              for p in itertools.combinations(range(6), d)}
    tabs = {}
    def reduce_column(h, s):
        # Drop row s; add c_i times that row to row i, for i < s.
        if (h, s) not in tabs:
            v = np.arange(q**h, dtype=I)[:, None]
            c = np.arange(q**s, dtype=I)[None, :]
            t = np.broadcast_to(v // q**(s+1) * q**s, (q**h, q**s)).copy()
            vs = v // q**s % q
            for i in range(s):
                t += ((v // q**i % q + vs * (c // q**i % q)) % q) * q**i
            tabs[h, s] = t
        return tabs[h, s]

    # Color projective points by old membership and membership in L1,L2,L1+L2.
    cells, point_types = {}, {}
    for p in itertools.combinations(range(6), 1):
        free, size = charts[p]
        ix = np.arange(size, dtype=I)
        x = np.zeros((6, size), dtype=I)
        x[p[0]] = 1
        for b, (h, scale) in free.items():
            if h:
                x[b] = ix // scale % q
        a,b,c,d,e,f = x
        if twoform:
            u, v, w = a*a+b*b, c*c+d*d, e*e+f*f
            old = ((v+w)*(u-v)) % q != 0
            plane = (c == 0) & (d == 0) & (f == 0)
            l1, l2 = plane & (e == 0), plane & ((b-2*a) % q == 0)
        else:
            val = (a*b+c*d+e*e-2*f*f) % q
            old = np.isin(val, [i*i % q for i in range(q)])
            plane = (b == 0) & (e == 0) & (f == 0)
            l1, l2 = plane & (d == 0), plane & ((d-2*c) % q == 0)
        code = old.astype(I) + 2*l1 + 4*l2 + 8*plane
        cells[p] = np.array([point_types.setdefault(int(k), len(point_types))
                             for k in code], dtype=I)
    attrs = [np.zeros((1,4), dtype=np.int64),
             np.array([[(k >> i) & 1 for i in range(4)] for k in point_types],
                      dtype=np.int64)]
    covers = [None, csr_matrix(np.ones((len(point_types), 1), dtype=np.int64))]
    full = [np.zeros(1, dtype=I), np.zeros(len(point_types), dtype=I)]
    valid = [np.ones(1, dtype=bool), attrs[1][:,0] == 1]

    # Two ambient subspaces receive the same color only when their multisets
    # of hyperplane colors agree. All downwards incidence counts then factor
    # exactly through these colors.
    for k in range(2, 7):
        ncells, types = {}, {}
        for p in itertools.combinations(range(6), k):
            free, size = charts[p]
            out = np.empty(size, dtype=I)
            batch = max(1, min(8192, 320000 // g(k)))
            for lo in range(0, size, batch):
                ix = np.arange(lo, min(lo+batch,size), dtype=I)
                cols = {b: ix // scale % q**h for b,(h,scale) in free.items()}
                child = np.empty((len(ix), g(k)), dtype=I)
                for s in range(k):
                    cp = p[:s]+p[s+1:]
                    cf = charts[cp][0]
                    j = np.zeros((len(ix), q**s), dtype=I)
                    j += np.arange(q**s, dtype=I) * cf[p[s]][1]
                    for b,(h,_) in free.items():
                        if h:
                            v = cols[b]
                            if h <= s:
                                j += (v * cf[b][1])[:,None]
                            else:
                                j += reduce_column(h,s)[v] * cf[b][1]
                    child[:,g(s):g(s+1)] = cells[cp][j]
                child.sort(axis=1)
                out[lo:lo+len(ix)] = np.fromiter(
                    (types.setdefault(row.tobytes(), len(types)) for row in child),
                    dtype=I, count=len(ix))
            ncells[p] = out
        cells = ncells
        z = np.frombuffer(b"".join(types), dtype=I).reshape(len(types), g(k))
        first = np.ones(z.shape, dtype=bool)
        first[:,1:] = z[:,1:] != z[:,:-1]
        loc = np.flatnonzero(first)
        ptr = np.r_[0, np.cumsum(first.sum(axis=1))]
        cc = csr_matrix((np.diff(np.r_[loc, z.size]).astype(np.int64),
                         z.ravel()[loc], ptr), shape=(len(types), len(attrs[-1])))
        covers.append(cc)
        raw = cc @ attrs[-1]
        assert np.all(raw % g(k-1) == 0)
        a = raw // g(k-1)
        attrs.append(a)
        F = (a[:,1] == q+1).astype(I) + 2*(a[:,2] == q+1)
        upper = np.repeat(np.arange(len(F)), np.diff(cc.indptr))
        lower = cc.indices
        unspanned = ((a[upper,0] == attrs[-2][lower,0]) &
                     ((F[upper] & ~full[-1][lower]) == 0))
        ok = np.ones(len(F), dtype=bool)
        ok[upper[unspanned]] = False
        full.append(F)
        valid.append(ok)
        print(name, "dim", k, "colors", len(types), "seconds",
              round(time.monotonic()-start,1), flush=True)
        del types, z, first, loc, upper, lower, unspanned

    # inc[d,j] counts j-dimensional rational subspaces inside each d-space.
    inc = {}
    for d in range(1,7):
        inc[d,d-1] = covers[d]
        for j in range(d-2,-1,-1):
            mat = covers[d] @ inc[d-1,j]
            assert np.all(mat.data % g(d-j) == 0)
            mat.data //= g(d-j)
            inc[d,j] = mat

    def gamma(m,n):
        flags = {}
        for d in range(7):
            for T in (0,1,2,3):
                r = d + T.bit_count()
                if not 1 <= r <= 6:
                    continue
                ok = valid[d].copy()
                for i in (0,1):
                    if T >> i & 1:
                        ok &= attrs[d][:,1+i] == 0
                if T == 3:
                    ok &= attrs[d][:,3] == 0
                if not ok.any():
                    continue
                v = np.zeros((len(ok), 1 << (r-1)), dtype=np.int64)
                v[:,0] = 1
                for (j,S), low in flags.items():
                    l = j + S.bit_count()
                    if j > d or l >= r:
                        continue
                    need = S & ~T
                    w = ((full[d] & need) == need).astype(np.int64)
                    if need & 1: w *= m
                    if need & 2: w *= n
                    if not (w[ok] != 0).any():
                        continue
                    cnt = low if j == d else inc[d,j] @ low
                    v[:,1 << (l-1):1 << l] += w[:,None] * cnt
                v[~ok] = 0
                flags[d,T] = v
        f = list(map(int, flags[6,0][0]))
        assert f[0] == 1 and f[1] == int(attrs[6][0,0])+m+n
        h = f.copy()
        for i in range(5):
            for s in range(32):
                if s & (1 << i):
                    h[s] -= h[s ^ (1 << i)]
        assert min(h) >= 0
        return tuple(sum(h[31 ^ S] for S in range(16)
                         if not (S & (S << 1)) and S.bit_count() == k)
                     for k in range(3))

    corners = {(m,n): gamma(m,n) for m,n in itertools.product((2,3), repeat=2)}
    print(name, "old points", int(attrs[6][0,0]), "corners", corners, flush=True)
    coef = []
    for k in range(3):
        a,b,c,d = [corners[i][k] for i in [(2,2),(3,2),(2,3),(3,3)]]
        coef.append([a,b-a,c-a,d-b-c+a])
    D = [[0]*3 for _ in range(3)]
    A,B,C = coef
    for i,j in itertools.product(range(4), repeat=2):
        D[(i&1)+(j&1)][(i>>1)+(j>>1)] += B[i]*B[j]-4*A[i]*C[j]
    print(name, "A,B,C in basis 1,m-2,n-2,(m-2)(n-2):", coef,
          "discriminant coefficient matrix:", D, flush=True)

for q, twoform in [(3,False), (5,False), (5,True)]:
    experiment(q,twoform)
```
