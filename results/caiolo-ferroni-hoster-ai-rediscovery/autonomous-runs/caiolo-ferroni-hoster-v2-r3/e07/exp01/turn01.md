```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd

def gaussians(n, q):
    B = [[0] * (n + 1) for _ in range(n + 1)]
    B[0][0] = 1
    for i in range(1, n + 1):
        B[i][0] = 1
        for j in range(1, i + 1):
            B[i][j] = B[i-1][j-1] + q**j * B[i-1][j]
    return B

def model(n, q, m):
    Q = q**m
    B, C = gaussians(n, q), gaussians(n, Q)
    F, H, lower = {}, {}, {}

    def add(T, r, counts):
        lower[T] = counts
        if not r:
            F[T] = H[T] = [1]
            return
        f, h = [0]*(r+1), [0]*r
        # Propositions 4.6 and 4.7, using lower rather than upper flat counts.
        # F_T = -sum N_U (-1)^gap [gap+1]_x F_U.
        # H_T = F_T + sum N_U (-x)^gap F_U.
        byrank = {}
        for U, N in counts.items():
            p = F[U]
            j = len(p) - 1
            g = byrank.setdefault(j, [0]*(j+1))
            for i, a in enumerate(p):
                g[i] += N*a
        for j, g in byrank.items():
            gap = r-j
            sign = (-1)**(gap-1)
            for i, a in enumerate(g):
                a *= sign
                for l in range(gap):
                    h[i+l] += a
                f[i+gap] += a
        for i, a in enumerate(h):
            f[i] += a
        assert h == h[::-1] and f == f[::-1]
        F[T], H[T] = f, h

    for k in range(n+1):
        add(("I", k), k, {("I", j): C[k][j] for j in range(k)})
        for s in range(k+1):
            counts = {("I", j): C[k][j] for j in range(k+1)}
            for j in range(k):
                b = min(j, s)
                N = [0]*(b+1)
                # Count pairs (L,U), dim_q L=l, L <= U intersect F_q^s.
                # Subfield-independent rational vectors are Q-independent.
                for l in range(b, -1, -1):
                    N[l] = B[s][l]*C[k-l][j-l] - sum(
                        B[t][l]*N[t] for t in range(l+1, b+1))
                    assert N[l] >= 0
                    if N[l]:
                        counts["A", j, l] = N[l]*q**(s-l)
                assert sum(N) == C[k][j]
            T = ("A", k, s)
            add(T, k+1, counts)
            assert H[T][0] == q**s * Q**comb(k, 2)
    return H, lower

def gamma(h):
    n = len(h)-1
    g, rem = [], h[:]
    for j in range(n//2+1):
        a = rem[j]
        g.append(a)
        for k in range(n-2*j+1):
            rem[j+k] -= a*comb(n-2*j, k)
    assert not any(rem)
    return g

def primitive(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    c = gcd(*a)
    return [v//c for v in a]

def sturm(a):
    a = primitive(a)
    b = primitive([i*a[i] for i in range(1, len(a))])
    S = [a]
    while b:
        S.append(b)
        bp = b if b[-1] > 0 else [-v for v in b]
        c = a
        while len(c) >= len(bp):
            off, lc = len(c)-len(bp), c[-1]
            c = [v*bp[-1] for v in c]
            for j, v in enumerate(bp):
                c[off+j] -= lc*v
            c = primitive(c)
        a, b = b, [-v for v in c]
    return S

def variations(values):
    v = [x > 0 for x in values if x]
    return sum(a != b for a, b in zip(v, v[1:]))

def certificate(g):
    assert g[0] != 0
    S = sturm(g)
    if len(S[-1]) > 1:
        import sympy as sp
        t = sp.Symbol("t")
        p = sp.Poly.from_list(g[::-1], t, domain="ZZ").sqf_part()
        S = sturm([int(v) for v in p.all_coeffs()[::-1]])
    assert len(S[-1]) == 1
    vm = variations([p[-1]*(-1)**(len(p)-1) for p in S])
    vz = variations([p[0] for p in S])
    vp = variations([p[-1] for p in S])
    return len(S[0])-1, (vm, vz, vp), vm-vz, vz-vp

def labeled(n, q, H, lower):
    # Independent labeled lattice: intersect all ambient hyperplanes with
    # the columns, then take all intersections. GF(q^2) = GF(q)[u].
    Q = q*q
    c, b = (1, 1) if q == 2 else (2, 0)  # u^2=c+b*u
    plus = [[(i%q+j%q)%q + q*((i//q+j//q)%q)
             for j in range(Q)] for i in range(Q)]
    mul = [[(i%q*(j%q)+c*(i//q)*(j//q))%q +
            q*((i%q*(j//q)+(i//q)*(j%q)+b*(i//q)*(j//q))%q)
            for j in range(Q)] for i in range(Q)]

    def pg(dim):
        for pivot in range(dim):
            for tail in product(range(Q), repeat=dim-pivot-1):
                yield (0,)*pivot + (1,) + tail

    cols = [(0,)+v for v in pg(n)]
    imask = (1 << len(cols))-1
    cols += [(1,)+a for a in product(range(q), repeat=n)]
    full = (1 << len(cols))-1
    flats = {full}
    for normal in pg(n+1):
        mask = 0
        for i, col in enumerate(cols):
            dot = 0
            for u, v in zip(normal, col):
                dot = plus[dot][mul[u][v]]
            if not dot:
                mask |= 1 << i
        flats.update([v & mask for v in flats])

    idim = {(Q**k-1)//(Q-1): k for k in range(n+1)}
    adim = {q**s: s for s in range(n+1)}
    def classify(v):
        k = idim[(v & imask).bit_count()]
        a = (v & ~imask).bit_count()
        return ("A", k, adim[a]) if a else ("I", k)

    types = {v: classify(v) for v in flats}
    rank = {v: T[1]+int(T[0]=="A") for v,T in types.items()}
    flats = sorted(flats, key=lambda v: rank[v])
    R = n+1
    rs = [rank[v] for v in flats]
    ids = [[] for _ in range(R+1)]
    for i, r in enumerate(rs):
        ids[r].append(i)
    down, up = [], [[] for _ in flats]
    for j, v in enumerate(flats):
        D = [i for r in range(rs[j]) for i in ids[r]
             if flats[i] & v == flats[i]]
        assert Counter(types[flats[i]] for i in D) == lower[types[v]]
        down.append(D)
        for i in D:
            up[i].append(j)

    # Literal Defs. 2.4, 2.8, 3.1: on [i,j] the transformed kernel is
    # (-1)^gap sum_w mu(i,w) x^(rank(w)-rank(i)). Divide by x-1.
    htop = {}
    for i in reversed(range(len(flats))):
        if rs[i] == R:
            htop[i] = [1]
            continue
        mu, total = {i: 1}, [0]*(R-rs[i])
        for j in up[i]:
            gap = rs[j]-rs[i]
            p = [0]*gap
            for w in down[j]:
                if w in mu:
                    p[rs[w]-rs[i]] += mu[w]
            mu[j] = -sum(p)
            a = 0
            for l, coeff in enumerate(p):
                a -= (-1)**gap * coeff
                for z, v in enumerate(htop[j]):
                    total[l+z] += a*v
        htop[i] = total
    assert htop[0] == H["A", n, n]
    print("labeled (r,q,m)", (R,q,2), "rank census", list(map(len,ids)),
          "H* ascending", htop[0], flush=True)

for q, n in [(2,2),(3,2),(2,3),(2,4)]:
    labeled(n, q, *model(n,q,2))

results, hist, bad = {}, Counter(), []
for q in (2,3):
    for m in range(2,13):
        H, _ = model(15, q, m)
        for r in range(5,17):
            h = H["A", r-1, r-1]
            g = gamma(h)
            results[r,q,m] = g
            sfdeg, V, neg, pos = certificate(g)
            hist[r, sfdeg, V, neg, pos] += 1
            if neg != sfdeg:
                bad.append((r,q,m))
                print("CANDIDATE (r,q,m)", (r,q,m), "H*", h, "G", g,
                      "squarefree degree", sfdeg, "V(-inf,0,+inf)", V,
                      "negative,positive", (neg,pos), flush=True)

print("completed", len(results), "candidate parameters", bad)
for row, count in sorted(hist.items()):
    print("(r,sqf degree,V,negative,positive), cases:", row, count)
for case in [(5,2,2),(7,2,2),(5,2,12),(5,3,12)]:
    g = results[case]
    print("(r,q,m)", case, "G content", gcd(*g), "primitive G ascending", primitive(g))

def sign_at(g, v):
    # Sign at -v, v>0 rational.
    a,b = v.numerator, v.denominator
    z,p = g[-1],1
    for c in reversed(g[:-1]):
        p *= b
        z = -a*z+p*c
    return (z>0)-(z<0)

grid = sorted({Fraction(j,8)*Fraction(2)**e
               for e in range(-14,38) for j in range(8,16)})
for r in range(5,17):
    d = (r-1)//2
    for scale in ("1","Q"):
        sep = []
        for v in grid:
            if all(sign_at(results[r,q,m], v*(1 if scale=="1" else q**m))
                   == (-1)**(len(sep)+1) for q in (2,3) for m in range(2,13)):
                sep.append(v)
                if len(sep) == d-1:
                    break
        if len(sep) == d-1:
            print("common separators r", r, "at t = -"+scale+" times",
                  [str(v) for v in sep])
for q in (2,3):
    decreasing = []
    for r in range(5,17):
        ratios = [Fraction(results[r,q,m][1],results[r,q,m][0]) for m in range(2,13)]
        if all(a>b for a,b in zip(ratios,ratios[1:])):
            decreasing.append(r)
    print("q", q, "ranks with strictly decreasing g1/g0 as m increases:", decreasing)
```
