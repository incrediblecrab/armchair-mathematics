```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb
from time import monotonic
import networkx as nx
import sympy as sp

def experiment(q, D=9):
    start = monotonic()
    N = q + 1
    full = (1 << N) - 1
    primes = iter(sp.primerange(2, 100000))
    reps, buckets, shape_id = {}, defaultdict(list), {}
    C = [[comb(i, j) for j in range(i + 1)] for i in range(D + 2)]

    @cache
    def masks(S):
        out = []
        T = S
        while T:
            out.append(T)
            T = (T - 1) & S
        return tuple(out + [0])

    # 0 = hub (in part A), 1 = singleton, 2 = terminal in part B.
    W = nx.Graph()
    W.add_nodes_from(range(N + 2*D))
    W.add_edges_from((0, h) for h in range(3, N))
    W.add_edges_from((h, h+1) for h in range(2, q))
    W.add_edge(q, 1)
    A, B = range(N, N+D), range(N+D, N+2*D)
    W.add_edges_from((a, v) for a in A for v in (1, 2))
    W.add_edges_from((b, v) for b in B for v in (0, 1))
    W.add_edges_from((a, b) for a in A for b in B)

    def shape(nodes):
        return (sum(1 << v for v in nodes if v < N),
                sum(N <= v < N+D for v in nodes), sum(v >= N+D for v in nodes))

    # A product of primes encodes the multiset of non-bridge matroid factors.
    # Bridge count is recovered from the rank. Isomorphism is checked exactly.
    @cache
    def block(S, a, b):
        nodes = [v for v in range(N) if S >> v & 1] + list(A[:a]) + list(B[:b])
        G = W.subgraph(nodes)
        if not nx.is_connected(G):
            return 0
        z = 1
        for L in nx.biconnected_components(G):
            if len(L) <= 2:
                continue
            key = shape(L)
            if key not in shape_id:
                H = G.subgraph(L).copy()
                sig = tuple(sorted(v for _, v in H.degree()))
                for p, K in buckets[sig]:
                    if nx.is_isomorphic(H, K):
                        break
                else:
                    p = int(next(primes))
                    reps[p] = (len(L)-1, key)
                    buckets[sig].append((p, H))
                shape_id[key] = p
            z *= shape_id[key]
        return z

    @cache
    def options(S, t):
        out = []
        for T in masks(S):
            if S and not (T & (S & -S)):
                continue
            n = t + 1 - T.bit_count()
            for a in range(max(0, n-D), min(n, D)+1):
                b = n-a
                if not S and not (a and b):
                    continue
                z = block(T, a, b)
                if z:
                    out.append((S ^ T, a, b, z))
        return out

    # Partitions of exactly this labelled support, with no singleton blocks.
    @cache
    def exact(S, a, b, k):
        n = S.bit_count() + a + b
        if not n:
            return {1: 1} if k == 0 else {}
        if max(a, b) > k or not (k < n <= 2*k):
            return {}
        m = n-k
        if m == 1:
            z = block(S, a, b)
            return {z: 1} if z else {}
        out = defaultdict(int)
        for t in range(1, k-m+2):
            for U, i, j, z in options(S, t):
                if i > a or j > b:
                    continue
                rest = exact(U, a-i, b-j, k-t)
                if not rest:
                    continue
                ways = (C[a][i] if S else C[a-1][i-1]) * C[b][j]
                for w, c in rest.items():
                    out[z*w] += ways*c
        return dict(out)

    @cache
    def lower(k, z):
        if z == 1:
            return {(j, 1): C[k][j] for j in range(k+1)}
        if z in reps and reps[z][0] == k:
            S, a, b = reps[z][1]
            out = Counter({(0, 1): 1, (k, z): 1})
            for T in masks(S):
                for i in range(a+1):
                    for j in range(b+1):
                        n = T.bit_count()+i+j
                        ways = C[a][i]*C[b][j]
                        for h in range(max(1, i, j, (n+1)//2), min(k, n)):
                            for w, v in exact(T, i, j, h).items():
                                out[h, w] += ways*v
            return dict(out)
        p = next(p for p in reps if z % p == 0)
        h = reps[p][0]
        out = Counter()
        for (i,u), c in lower(h,p).items():
            for (j,v), e in lower(k-h,z//p).items():
                out[i+j,u*v] += c*e
        return dict(out)

    # Proposition 4.6: bottom-to-flat augmented polynomial, by lower type.
    @cache
    def aug(k, z):
        if k == 0:
            return (1,)
        out = [0]*(k+1)
        for (h,w), c in lower(k,z).items():
            if h == k:
                continue
            c *= (-1)**(k-h+1)
            for i, v in enumerate(aug(h,w)):
                v *= c
                for j in range(i, i+k-h+1):
                    out[j] += v
        assert out == out[::-1]
        return tuple(out)

    # At (i,j), store the coefficient of binom(a,i)binom(b,j).
    layers = [{(0,0):(1,)}]
    for k in range(1, D+1):
        layer = {}
        for i in range(k+1):
            for j in range(k+1):
                dist = Counter()
                for S in masks(full):
                    n = i+j+S.bit_count()
                    if k < n <= 2*k:
                        dist.update(exact(S,i,j,k))
                if dist:
                    f = [0]*(k+1)
                    for w,c in dist.items():
                        for e,v in enumerate(aug(k,w)):
                            f[e] += c*v
                    layer[i,j] = f
        layers.append(layer)
        if k < 6:
            continue
        d, r, s = k, k+1, k//2
        raw = {}
        for i in range(d+1):
            for j in range(d+1):
                H = [0]*(d+1)
                # Eliminate F*_top between Props. 4.6 and 4.7.
                for h, layer0 in enumerate(layers):
                    c = (-1)**(r-h+1)
                    for e,v in enumerate(layer0.get((i,j), ())):
                        for l in range(e,e+r-h):
                            H[l] += c*v
                assert H == H[::-1]
                g = []
                for e in range(s+1):
                    v = H[e]
                    g.append(v)
                    for l in range(d-2*e+1):
                        H[e+l] -= v*C[d-2*e][l]
                assert not any(H)
                if any(g):
                    raw[i,j] = g

        anchorsum = max(2,r-q)
        polys = []
        sample = None
        for a in range(1, anchorsum):
            b = anchorsum-a
            # Vandermonde translation = mixed forward differences at (a,b).
            Q = defaultdict(lambda: [0]*(s+1))
            for (i,j), g in raw.items():
                for h in range(max(0,i-a),i+1):
                    for l in range(max(0,j-b),j+1):
                        v = C[a][i-h]*C[b][j-l]
                        u = Q[h,l]
                        for e in range(s+1):
                            u[e] += v*g[e]
            if sample is None:
                sample = (a,b,tuple(Q[0,0]))
            polys.extend(tuple(v) for v in Q.values() if any(v))
        def signedmin(c, sign):
            a,b = c.numerator,c.denominator
            weights = [(-a)**i*b**(s-i) for i in range(s+1)]
            return min(sign*sum(x*y for x,y in zip(g,weights)) for g in polys)
        preferred = {7:[(1,32),(1,2)], 8:[(1,64),(1,4)],
                     9:[(1,64),(1,8),(1,1)], 10:[(1,128),(1,8),(1,2)]}
        probes = [Fraction(a,b) for a,b in preferred[r]]
        minima = [signedmin(c,(-1)**i) for i,c in enumerate(probes,1)]
        if min(minima) <= 0:
            probes, minima = [], []
            for e in range(-20,12):
                for j in range(48):
                    c = Fraction(2)**e * Fraction(48+j,48)
                    m = signedmin(c,(-1)**(len(probes)+1))
                    if m > 0:
                        probes.append(c)
                        minima.append(m)
                    if len(probes) == s-1:
                        break
                if len(probes) == s-1:
                    break
        cert = [min(g[0] for g in polys), *minima, min(g[-1] for g in polys)]
        passed = len(probes)==s-1 and min(cert)>0
        print("q,r =", (q,r), "anchors =", anchorsum-1, "nonzero Q =", len(polys),
              "probes =", [str(v) for v in probes], "signed minima =", cert,
              "PASS" if passed else "UNRESOLVED", "sample (a,b,Gamma) =", sample,
              "seconds =", round(monotonic()-start,1), flush=True)
        if not passed:
            t = sp.Symbol("t")
            for a in (1,2,3,4,6,9,16,40,100,1000):
                for b in (1,2,3,4,6,9,16,40,100,1000):
                    if a+b < anchorsum:
                        continue
                    g = [0]*(s+1)
                    for (i,j), v in raw.items():
                        m = comb(a,i)*comb(b,j)
                        for l in range(s+1):
                            g[l] += m*v[l]
                    P = sp.Poly.from_list(g[::-1],t).sqf_part()
                    if P.count_roots(-sp.oo,0) != P.degree():
                        print("FLAG FOR DIRECT INVERSION:", q,r,a,b,g,flush=True)
                        return
    for f in (aug,lower,exact,options,block,masks):
        f.cache_clear()

for q in (4,5,6):
    experiment(q)
```
