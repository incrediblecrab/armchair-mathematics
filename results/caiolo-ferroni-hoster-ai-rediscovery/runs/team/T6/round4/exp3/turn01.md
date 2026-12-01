```python
from itertools import combinations
from math import comb
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix

def field(s, modulus):
    q = 1 << s
    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return v
    m = [[mul(a, b) for b in range(q)] for a in range(q)]
    powers = [1]
    for _ in range(q - 2):
        powers.append(m[2][powers[-1]])
    assert len(set(powers)) == q - 1
    return m

def slope_classes(m):
    q = len(m)
    gens = [
        [x ^ 1 for x in range(q)] + [q],
        m[2] + [q],
        [q] + [m[x].index(1) for x in range(1, q)] + [0],
        [m[x][x] for x in range(q)] + [q],
    ]
    for k in (4, 5, 6):
        candidates = []
        if (q, k) == (16, 5):
            candidates += [(0, 1, 6, 7, q), (0, 1, 2, 4, q)]
        candidates += [(0, 1, *a, q) for a in combinations(range(2, q), k-3)]
        seen = set()
        for a in candidates:
            if a in seen:
                continue
            orbit, todo = {a}, [a]
            while todo:
                b = todo.pop()
                for g in gens:
                    c = tuple(sorted(g[x] for x in b))
                    if c not in orbit:
                        orbit.add(c)
                        todo.append(c)
            assert not seen.intersection(orbit)
            seen.update(orbit)
            yield a, len(orbit)
        assert len(seen) == comb(q+1, k)

def ambient(s, m):
    q, n = 1 << s, 2*s
    scalebits = [[1 << (m[a][v % q] + q*m[a][v // q])
                  for v in range(q*q)] for a in range(1, q)]
    bits = scalebits[0]
    reps, sizes, covers = {}, {}, {}
    reps[n], sizes[n] = [tuple(range(q*q))], np.array([1], dtype=np.int64)
    for k in range(n, 0, -1):
        hps = [tuple(i for i in range(1 << k) if (a & i).bit_count() % 2 == 0)
               for a in range(1, 1 << k)]
        # In increasing index order, each kernel is parametrized linearly
        # by its free bits (the least set bit of a is the pivot).
        for h in hps:
            assert all(h[i] == h[i & (i-1)] ^ h[i & -i] for i in range(1, len(h)))
        children, weights, owner = [], [], {}
        cols = np.empty((len(reps[k]), len(hps)), dtype=np.int32)
        for row, P in enumerate(reps[k]):
            pb = [bits[v] for v in P]
            for j, h in enumerate(hps):
                mask = sum(pb[i] for i in h)
                c = owner.get(mask)
                if c is None:
                    Q = tuple(P[i] for i in h)
                    c = len(children)
                    children.append(Q)
                    images = {sum(tab[v] for v in Q) for tab in scalebits}
                    assert mask in images
                    weights.append(len(images))
                    owner.update(dict.fromkeys(images, c))
                cols[row, j] = c
        reps[k-1], sizes[k-1] = children, np.array(weights, dtype=np.int64)
        indptr = np.arange(len(reps[k])+1, dtype=np.int32)*len(hps)
        A = csr_matrix((np.ones(cols.size, dtype=np.int64), cols.ravel(), indptr),
                       shape=(len(reps[k]), len(children)))
        A.sum_duplicates()
        covers[k] = A
        assert np.array_equal(A.T @ sizes[k], sizes[k-1]*((1 << (n-k+1))-1))
    counts = [int(sizes[k].sum()) for k in range(n+1)]
    for k in range(1,n+1):
        assert counts[k]*((1 << k)-1) == counts[k-1]*((1 << (n-k+1))-1)
    print("ambient", q, counts, "scalar orbits", [len(reps[k]) for k in range(n+1)],
          flush=True)
    return reps, sizes, covers

def spans(P, k, allowed):
    basis = [0]*k
    rank = 0
    for i, v in enumerate(P):
        if not allowed[v]:
            continue
        while i:
            j = i.bit_length()-1
            if basis[j]:
                i ^= basis[j]
            else:
                basis[j] = i
                rank += 1
                if rank == k:
                    return True
                break
    return False

def run_case(s, m, ambient_data, a):
    q, n = 1 << s, 2*s
    reps, sizes, covers = ambient_data
    allowed = [False]*(q*q)
    for slope in a:
        for u in range(1,q):
            v = q*u if slope == q else u + q*m[slope][u]
            allowed[v] = True
    assert sum(allowed) == len(a)*(q-1)
    flatcounts = [1]
    full4 = sum(int(w) for P,w in zip(reps[4],sizes[4]) if all(allowed[v] for v in P[1:]))
    # Columns store augmented coefficients followed by flag-f entries.
    # Lift on the unfiltered ambient lattice; filter only at a flag endpoint.
    lifted = [np.ones((1,2), dtype=np.int64)]
    for k in range(1,n+1):
        good = np.array([spans(P,k,allowed) for P in reps[k]], dtype=bool)
        flatcounts.append(int(sizes[k] @ good.astype(np.int64)))
        F = np.zeros((len(good), k+1), dtype=np.int64)
        flags = np.zeros((len(good), 1 << (k-1)), dtype=np.int64)
        for j in range(k):
            d = k-j
            Y = covers[k] @ lifted[j]
            div = (1 << d)-1
            assert not np.any(Y % div)
            Y //= div
            lifted[j] = Y
            Z = Y[:, :j+1] if d % 2 else -Y[:, :j+1]
            for shift in range(d+1):
                F[:, shift:shift+j+1] += Z
            start = (1 << (j-1)) if j else 0
            flags[:, start:start+Y.shape[1]-j-1] = Y[:, j+1:]
        X = np.concatenate((F,flags),axis=1)
        X[~good,:] = 0
        lifted.append(X)
    assert flatcounts[1] == sum(allowed) and flatcounts[-1] == 1
    # Prop. 4.7, using both the shifted and the reversed identities.
    H, xH = [0]*(n+1), [0]*(n+1)
    for j in range(n+1):
        d = n-j
        for i,z in enumerate(lifted[j][0,:j+1]):
            term = (-1)**d * int(z)
            H[d+i] += term
            xH[i] += term
    assert H[-1] == xH[0] == 0 and H[:-1] == xH[1:]
    H.pop()
    D = n-1
    assert H == H[::-1]
    gamma = []
    for i in range(D//2+1):
        gamma.append(H[i]-sum(c*comb(D-2*j,i-j) for j,c in enumerate(gamma)))
    # Independent polynomial computation, via flag inversion and Theorem 4.9.
    beta = [int(v) for v in lifted[n][0,n+1:]]
    for j in range(D):
        for mask in range(1 << D):
            if mask & (1 << j):
                beta[mask] -= beta[mask ^ (1 << j)]
    assert min(beta) >= 0
    g2 = [0]*len(gamma)
    for mask in range(1 << (D-1)):
        if not (mask & (mask << 1)):
            g2[mask.bit_count()] += beta[((1 << D)-1) ^ mask]
    assert g2 == gamma
    return flatcounts, full4, H, gamma

def disc(g):
    a,b,c,*rest = g
    if not rest:
        return b*b-4*a*c
    d, = rest
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d

def signs_certificate(gs):
    deg = len(gs[0])-1
    def ev(g,f):
        p,q = f.numerator, f.denominator
        return sum(a*(-p)**j*q**(deg-j) for j,a in enumerate(g))
    grid = sorted({Fraction(p,q) for p in range(1,81) for q in range(1,81)},
                  key=lambda x:(x.numerator+x.denominator,x.denominator))
    pts = [Fraction(0)]
    for j in range(1,deg):
        hits = [f for f in grid if f > pts[-1] and all((-1)**j*ev(g,f)>0 for g in gs)]
        if not hits:
            return None
        pts.append(hits[0])
    margins = [min((-1)**j*ev(g,f) for g in gs) for j,f in enumerate(pts)]
    margins.append(min(g[-1] for g in gs))
    return [str(-f) for f in pts], margins

for s, modulus in [(3,0b1011),(4,0b10011)]:
    q = 1 << s
    m = field(s,modulus)
    cases = list(slope_classes(m))
    print("classes",q,cases,flush=True)
    data = ambient(s,m)
    bysize = {4:[],5:[],6:[]}
    for a, orbit in cases:
        fc, full, H, g = run_case(s,m,data,a)
        bysize[len(a)].append(g)
        print("q",q,"slopes",a,"orbit",orbit,"flats",fc,"full4",full,
              "gamma",g,"H_ascending",H,"disc",disc(g),flush=True)
    for k,gs in bysize.items():
        print("certificate",q,k,signs_certificate(gs),flush=True)
    print("field-wide certificate",q,signs_certificate(sum(bysize.values(),[])),flush=True)
```
