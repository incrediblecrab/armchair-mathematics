```python
from itertools import combinations, permutations
from math import comb, factorial, prod

def gammas(q, n):
    G = [[1]]
    for b in range(1, 9):
        old = G[-1]
        G.append([1] + [old[j-1] + q**j * old[j] for j in range(1, b)] + [1])

    H = {(0, 0): [1]}
    K = {}
    out = {}
    for a in range(3):
        for b in range(9):
            if a + b == 0:
                continue
            # The signed reversed characteristic polynomial is prod(c*x-1).
            # Remove one factor x-1 to obtain the off-diagonal reduced kernel.
            factors = [(n-1)**j for j in range(a)] + [q**j for j in range(b)]
            factors.remove(1)
            p = [1]
            for c in factors:
                p = [-p[0]] + [c*p[k-1]-p[k] for k in range(1, len(p))] + [c*p[-1]]
            K[a, b] = p

            # H * reduced_kernel = -delta, using lower-flat multiplicities.
            h = [0] * (a+b)
            for i in range(a+1):
                for j in range(b+1):
                    if (i, j) == (a, b):
                        continue
                    m = (n if (a, i) == (2, 1) else 1) * G[b][j]
                    for k, v in enumerate(H[i, j]):
                        for l, w in enumerate(K[a-i, b-j]):
                            h[k+l] += m*v*w
            H[a, b] = h
            assert h == h[::-1]
            if a == 2 and b in (7, 8):
                d = a+b-1
                rem = h.copy()
                g = []
                for k in range(d//2+1):
                    v = rem[k]
                    g.append(v)
                    for j in range(d-2*k+1):
                        rem[k+j] -= v*comb(d-2*k, j)
                assert not any(rem)
                assert g[0] == (n-1)*q**comb(b, 2)
                out[b] = g
    return out

indices = [I for k in range(1, 5) for I in combinations(range(4), k)]
terms = {I: [(p, (-1)**sum(x > y for x, y in combinations(p, 2)))
             for p in permutations(I)] for I in indices}

def minors(g):
    derivative = [(i+1)*g[i+1] for i in range(4)] + [0]
    B = [[0]*4 for _ in range(4)]
    for i in range(1, 5):
        for j in range(i):
            c = g[i]*derivative[j] - g[j]*derivative[i]
            for k in range(i-j):
                B[i-1-k][j+k] += c
    assert B == list(map(list, zip(*B)))
    return {I: sum(sign*prod(B[i][j] for i, j in zip(I, p))
                   for p, sign in terms[I]) for I in indices}

# Exact interpolation on consecutive integers starting at zero.
# Return coefficients in both ordinary powers and falling factorials.
def interpolate(vals):
    v = list(vals)
    ff = []
    for k in range(len(vals)):
        c, r = divmod(v[0], factorial(k))
        assert r == 0
        ff.append(c)
        v = [y-x for x, y in zip(v, v[1:])]
    p = [ff[-1]]
    for k in reversed(range(len(ff)-1)):
        p = [ff[k]-k*p[0]] + [p[j-1]-k*p[j] for j in range(1, len(p))] + [p[-1]]
    return p, ff

def at(p, t):
    z = 0
    for v in reversed(p):
        z = z*t + v
    return z

tables = {}
mixed = []
powers = [2, 4, 8, 16, 32, 64, 128, 256, 1024, 65536]
# deg_q H[a,b] <= binom(b,2): each convolution term has degree at most
# binom(j,2) + j*(b-j) + binom(b-j,2). A k-minor thus has degree <= 2*k*binom(s,2).
for q in dict.fromkeys(powers + list(range(2, 227))):
    A, C = gammas(q, 3), gammas(q, 4)
    for s in (7, 8):
        slope = [c-a for a, c in zip(A[s], C[s])]
        # Affineness: for a=2 the i=0 term has affine kernel, the i=1
        # term has multiplicity n, and only the i=2 term has affine lower H.
        gs = [[a+t*b for a, b in zip(A[s], slope)] for t in range(9)]
        if q == 2:
            assert gs[8] == gammas(q, 11)[s]
        ds = [minors(g) for g in gs]
        if q == 2:
            print("base (s,q,n)", (s,2,3), "gamma ascending", gs[0],
                  "det", ds[0][(0,1,2,3)], flush=True)
        for I in indices:
            k = len(I)
            vals = [d[I] for d in ds]
            p, _ = interpolate(vals[:2*k+1])
            assert all(at(p,t) == v for t,v in enumerate(vals))
            if min(p) < 0 or p[0] <= 0:
                import sympy as sp
                t = sp.Symbol("t")
                P = sp.Poly.from_list(p[::-1], gens=t)
                roots = P.intervals(eps=sp.Rational(1,8), inf=0) if not P.is_zero else []
                probes = {0}
                for (lo, hi), mult in roots:
                    probes.update(range(max(0,int(lo)-1), int(hi)+3))
                for T in sorted(probes):
                    if at(p,T) < 0:
                        g = gammas(q,3+T)[s]
                        assert minors(g)[I] == at(p,T)
                        print("WITNESS (s,q,n)", (s,q,3+T), "g ascending", g,
                              "indices (zero-based)", I, "minor", at(p,T), flush=True)
                        raise SystemExit
                mixed.append((s,q,I,len(roots)))
            if q <= 2 + 2*k*comb(s,2):
                tables[s,I,q] = p

print("fixed-q exceptions to positive power-coefficient certificate in n-3:",
      len(mixed), mixed[:10], flush=True)

# Try to certify the entire parameter quadrant, not just the sampled fields.
# For integer q>=2, falling factorials of q-2 are also nonnegative.
for s in (7, 8):
    for k in range(1, 5):
        D = 2*k*comb(s,2)
        bad_power, bad_falling = [], []
        pos = zero = neg = 0
        for I in (I for I in indices if len(I) == k):
            for j in range(2*k+1):
                v = [tables[s,I,q][j] for q in range(2,D+3)]
                p, ff = interpolate(v)
                pos += sum(c > 0 for c in p)
                zero += p.count(0)
                neg += sum(c < 0 for c in p)
                if min(p) < 0:
                    bad_power.append((I,j))
                if min(ff) < 0:
                    bad_falling.append((I,j))
            assert tables[s,I,2][0] > 0
        print("s,k", (s,k), "bivariate power coefficients (+,0,-)", (pos,zero,neg),
              "columns failing power/falling positivity", (len(bad_power),len(bad_falling)),
              "first failing falling columns", bad_falling[:3], flush=True)
```
