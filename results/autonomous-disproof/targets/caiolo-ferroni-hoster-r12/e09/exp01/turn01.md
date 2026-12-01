```python
from collections import Counter
from functools import cache
from itertools import accumulate, product
from math import comb, gcd, prod
from time import monotonic

# Coefficients throughout are in ascending order.
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p

def primitive(p):
    p = trim(p)
    if not p:
        return []
    g = gcd(*p)
    return [v // g for v in p] if g != 1 else p

def sturm(p):
    p = primitive(p)
    seq = [p]
    b = primitive([i * p[i] for i in range(1, len(p))])
    while b:
        a = seq[-1]
        seq.append(b)
        while len(a) >= len(b):
            shift = len(a) - len(b)
            scale = abs(b[-1])
            lead = a[-1] if b[-1] > 0 else -a[-1]
            a = [scale * v for v in a]
            for i, v in enumerate(b):
                a[shift+i] -= lead * v
            a = trim(a)
        b = primitive([-v for v in a])

    def variations(vals):
        signs = [v > 0 for v in vals if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return (len(seq[-1]) - 1,
            variations(f[-1] * (-1)**(len(f)-1) for f in seq),
            variations(f[0] for f in seq),
            variations(f[-1] for f in seq))

def gamma(h):
    n = len(h) - 1
    assert h == h[::-1] and h[0] > 0
    rem = list(h)
    g = []
    for i in range(n//2 + 1):
        v = rem[i]
        g.append(v)
        for j in range(n-2*i+1):
            rem[i+j] -= v * comb(n-2*i, j)
    assert not any(rem)
    return trim(g)

def rank(P):
    return sum(P[1:]) - P[0]

def from_rows(rows, s, augmented):
    # rows[i] = sum over old rank-i flats of (A^{-1})_{0,F}.
    # The new top's inverse entry uses [s-i+1]_x; adding its
    # proper-flat Z terms cancels the last monomial, giving [s-i]_x.
    degree = s if augmented else s-1
    diff = [0] * (degree+2)
    for i in range(s):
        gap = s-i
        width = gap + int(augmented)
        for j, c in enumerate(rows[i]):
            v = c if gap % 2 else -c
            diff[j] += v
            diff[j+width] -= v
    return list(accumulate(diff[:-1]))

def binary_check(lower, solve):
    # Quotient coordinates: (u,0), (0,u), (u,u) in F_2^2 + F_2^2.
    blocks = [[u for u in (1,2,3)], [u << 2 for u in (1,2,3)],
              [u ^ (u << 2) for u in (1,2,3)]]
    points = sum(blocks, [])
    flats = {}
    for mask in range(1 << len(points)):
        span = {0}
        for j, p in enumerate(points):
            if mask >> j & 1:
                span |= {v ^ p for v in span}
        closed = sum(1 << j for j, p in enumerate(points) if p in span)
        b = [(1 + sum(p in span for p in block)).bit_length()-1
             for block in blocks]
        r = len(span).bit_length()-1
        flats[closed] = (sum(b)-r, *sorted(b))

    for f, P in flats.items():
        explicit = Counter(T for e, T in flats.items() if e & f == e)
        assert lower(P) == explicit, (f, P, lower(P), explicit)

    # Independent use of the paper's definitions on the explicit poset.
    order = sorted(flats, key=lambda e: rank(flats[e]))
    top = order[-1]
    direct = {top: [1]}
    for f in reversed(order[:-1]):
        rf = rank(flats[f])
        h = [0] * (rank(flats[top])-rf)
        mu = {f: 1}
        for e in order:
            if e == f or e & f != f:
                continue
            mu[e] = -sum(v for w, v in mu.items() if w & e == w)
            gap = rank(flats[e])-rf
            p = [0] * (gap+1)
            for w, v in mu.items():
                if w & e == w:
                    p[rank(flats[w])-rf] += (-1)**gap * v
            assert sum(p) == 0
            for i, v in enumerate(accumulate(p[:-1])):
                for j, c in enumerate(direct[e]):
                    h[i+j] -= v*c
        direct[f] = h
    rows, _ = solve(flats[top])
    assert direct[0] == from_rows(rows, 4, False)
    print("BINARY CROSS-CHECK: every lower-interval type count matched;",
          "flats by rank", sorted(Counter(map(rank, flats.values())).items()),
          "non-direct triple-of-lines flats", lower(flats[top])[(0,1,1,1)],
          "definition H*", direct[0], flush=True)

def scan(q):
    @cache
    def gauss(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return gauss(n-1,k-1) + q**k * gauss(n-1,k)

    @cache
    def core(d):
        records = []
        for k in range(d+1):
            n = d-k
            for i in range(n+1):
                for j in range(n-i+1):
                    pair = (gauss(d,k) * gauss(n,i) * gauss(n-i,j)
                            * q**(i*j))
                    for l in range(n-max(i,j)+1):
                        ways = 0
                        # h = dim(W intersect (U+V)). Inside U+V
                        # this intersection is a graph of an isomorphism.
                        for h in range(max(0,l-(n-i-j)), min(i,j,l)+1):
                            gl = prod(q**h-q**z for z in range(h))
                            ways += (gauss(i,h)*gauss(j,h)*gl
                                     * gauss(n-i-j,l-h)*q**((i+j-h)*(l-h)))
                        if ways:
                            records.append((k,k+i,k+j,k+l,pair*ways))
        return records

    @cache
    def lifts(a, d, t):
        return [(t+e, gauss(a-d,e)*q**((d-t)*e)) for e in range(a-d+1)]

    def lower(P):
        d, a, b, c = P
        counts = Counter()
        for k, i, j, l, m in core(d):
            for (u,nu), (v,nv), (w,nw) in product(
                    lifts(a,d,i), lifts(b,d,j), lifts(c,d,l)):
                counts[(k,*sorted((u,v,w)))] += m*nu*nv*nw
        assert counts[P] == 1
        return counts

    @cache
    def solve(P):
        r = rank(P)
        if r == 0:
            return [], [1]
        rows = [[0]*(i+1) for i in range(r)]
        for T, m in lower(P).items():
            if T == P:
                continue
            i = rank(T)
            assert i < r
            row = rows[i]
            for j, v in enumerate(solve(T)[1]):
                row[j] += m*v
        return rows, from_rows(rows, r, True)

    if q == 2:
        binary_check(lower, solve)

    cases = Counter()
    base = unequal = proper = repeated = 0
    for d in range(2, 10):
        for a in range(d, 19):
            for b in range(a, 19):
                for c in range(b, 19+d-a-b):
                    P = (d,a,b,c)
                    r = rank(P)
                    base += 1
                    unequal += int(a < b < c)
                    rows, _ = solve(P)
                    # Include the full matroid even if its rank is below 7.
                    for s in range(min(r,7),r+1):
                        h = from_rows(rows,s,False)
                        g = gamma(h)
                        m = len(g)-1
                        gd, vm, vz, vp = sturm(g)
                        simple_pass = (gd == 0 and vm-vz == m and
                                       0 <= s-1-2*m <= 1)
                        if not simple_pass:
                            import sympy as sp
                            x = sp.Symbol("x")
                            hp = sp.Poly.from_list(h[::-1],x,domain=sp.ZZ)
                            sf = hp.sqf_part()
                            sfcoeff = [int(v) for v in reversed(sf.all_coeffs())]
                            gcddeg, v1, v2, v3 = sturm(sfcoeff)
                            assert gcddeg == 0
                            if v1-v3 < sf.degree():
                                print("COUNTEREXAMPLE q,d,a1,a2,a3,s",q,*P,s,
                                      "H* ascending",h,"gamma",g,
                                      "square-free H* ascending",sfcoeff,
                                      "Sturm variations (-inf,0,+inf)",(v1,v2,v3),
                                      "distinct nonreal roots",sf.degree()-(v1-v3),
                                      flush=True)
                                return False
                            assert v1-v2 == sf.degree() and h[0] != 0
                            repeated += int(sf.degree() != hp.degree())
                        cases[s] += 1
                        proper += int(s < r)
                        if (q,P,s) == (2,(2,2,3,6),9):
                            print("ASYMMETRIC EXAMPLE q,d,a1,a2,a3,s",q,*P,s,
                                  "H* ascending",h,"gamma",g,
                                  "H* Sturm (gcd degree,V-,V0,V+)",sturm(h),
                                  flush=True)
    print("q",q,"full matroids",base,"strictly unequal triples",unequal,
          "proper truncations",proper,"total cases",sum(cases.values()),
          "cases with repeated roots",repeated,"tested by rank",sorted(cases.items()),
          flush=True)
    return True

start = monotonic()
for q in (2,3,5,16,256):
    if not scan(q):
        break
else:
    print("ENTIRE GRID PASSED", "seconds", round(monotonic()-start,2))
```
