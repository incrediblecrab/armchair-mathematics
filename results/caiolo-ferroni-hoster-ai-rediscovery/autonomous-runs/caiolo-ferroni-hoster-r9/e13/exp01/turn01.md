```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations_with_replacement, product
from math import comb, gcd, prod

@cache
def gaussian(d, e, q):
    if e == 0 or e == d:
        return 1
    return gaussian(d-1, e-1, q) + q**e * gaussian(d-1, e, q)

def points(d, q):
    return (q**d - 1) // (q - 1)

@cache
def size(F):
    return sum(points(d, q) for d, q in F)

@cache
def dim(F):
    return sum(d for d, q in F)

@cache
def subspaces(F):
    counts = Counter()
    for es in product(*(range(d+1) for d, q in F)):
        T = tuple(sorted((e, q if e > 1 else 2)
                         for e, (d, q) in zip(es, F) if e))
        counts[T] += prod(gaussian(d, e, q) for e, (d, q) in zip(es, F))
    return tuple(counts.items())

@cache
def one_span(d, q):
    # Entry u counts spanning (d+u)-subsets in a fixed d-space.
    return tuple(sum(gaussian(d, e, q) * (-1)**(d-e)
                     * q**comb(d-e, 2) * comb(points(e, q), d+u)
                     for e in range(d+1)) for u in range(5))

@cache
def span(F):
    p = (1, 0, 0, 0, 0)
    for d, q in F:
        b = one_span(d, q)
        p = tuple(sum(p[j]*b[u-j] for j in range(u+1)) for u in range(5))
    assert min(p) >= 0
    return p

def finish(rows, R, inverse=False):
    # For A=Q^{-1}, rows[j]=sum_{rank W=j} A[0,W].
    # New A uses -Q_gap; H*=AZ uses Z_gap-Q_gap instead.
    D = R if inverse else R-1
    diff = [0]*(D+2)
    for j in range(R):
        gap = R-j
        width = gap + int(inverse)
        sign = 1 if gap % 2 else -1
        for i, v in enumerate(rows[j]):
            diff[i] += sign*v
            diff[i+width] -= sign*v
    assert sum(diff) == 0
    return tuple(accumulate(diff[:-1]))

boolean = [(1,)]
for r in range(1, 18):
    boolean.append(finish([tuple(comb(r,j)*v for v in boolean[j])
                           for j in range(r)], r, True))

@cache
def inverse_entry(F, k):
    if size(F) <= dim(F)+k:
        return boolean[size(F)]
    r = dim(F)+k
    return finish(lower_rows(F, k), r, True)

@cache
def lower_rows(F, k):
    n, s = size(F), dim(F)
    r = min(n, s+k)
    if n <= s+k:
        return tuple(tuple(comb(n,j)*v for v in boolean[j]) for j in range(r))
    rows = [[0]*(j+1) for j in range(r)]
    low = [0]*r
    for T, m in subspaces(F):
        b = dim(T)
        for u, count in enumerate(span(T)[:k]):
            j = b+u
            if j < r:
                low[j] += m*count
        if T != F and size(T)-b >= k:
            j = b+k
            for i, v in enumerate(inverse_entry(T, k)):
                rows[j][i] += m*v
    for j, count in enumerate(low):
        for i, v in enumerate(boolean[j]):
            rows[j][i] += count*v
    return tuple(map(tuple, rows))

def gamma(H):
    D = len(H)-1
    assert H == H[::-1] and H[0] > 0
    g = []
    for j in range(D//2+1):
        g.append(H[j]-sum(v*comb(D-2*i, j-i) for i, v in enumerate(g)))
    assert min(g) >= 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def primitive(p):
    c = gcd(*p)
    return tuple(a//c for a in p) if c else ()

def negrem(a, b):
    # Pseudo-division with positive rescalings preserves Sturm signs.
    while len(a) >= len(b):
        shift = len(a)-len(b)
        g = gcd(a[-1], b[-1])
        fac = abs(b[-1])//g
        mult = (a[-1]//g)*(1 if b[-1] > 0 else -1)
        z = [v*fac for v in a]
        for j, v in enumerate(b):
            z[j+shift] -= mult*v
        while z and not z[-1]:
            z.pop()
        a = z
    return primitive([-v for v in a])

def variations(vals):
    signs = [v > 0 for v in vals if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    seq = [primitive(g)]
    if len(g) > 1:
        seq.append(primitive([i*g[i] for i in range(1, len(g))]))
        while len(seq[-1]) > 1:
            rem = negrem(seq[-2], seq[-1])
            if not rem:
                break
            seq.append(rem)
    V = (variations(p[-1] * (-1)**(len(p)-1) for p in seq),
         variations(p[0] for p in seq), variations(p[-1] for p in seq))
    return len(seq[-1])-1, V

@cache
def certificate(g):
    gcd_degree, v = sturm(g)
    if gcd_degree == 0:
        return ((1, len(g)-1, v),)
    import sympy as sp
    t = sp.Symbol("t")
    factors = sp.Poly.from_list(list(reversed(g)), t, domain=sp.ZZ).sqf_list()[1]
    result = []
    for p, mult in factors:
        gd, v = sturm(tuple(map(int, reversed(p.all_coeffs()))))
        assert gd == 0
        result.append((mult, p.degree(), v))
    return tuple(result)

def direct_check(k, R):
    # PG(1,2) + PG(1,3): reconstruct flats from all 128 subset ranks.
    # Evaluate -bar(K)^{-1} directly at R distinct integers.
    F = ((2,2),(2,3))
    rk = [min(R, m.bit_count(), k+min(2,(m&7).bit_count())
              +min(2,(m>>3).bit_count())) for m in range(128)]
    flats = sorted((m for m in range(128)
                    if all(rk[m|e] > rk[m] for e in (1<<i for i in range(7))
                           if not m&e)), key=lambda m: (rk[m],m))
    mu = {}
    above = {a: [b for b in flats if b != a and a&b == a] for a in flats}
    for a in flats:
        row = {a: 1}
        for b in above[a]:
            row[b] = -sum(v for z, v in row.items() if z&b == z)
        mu[a] = row
    H = finish(lower_rows(F,k), R)
    for x in range(2, R+2):
        h = {127: 1}
        for a in reversed(flats[:-1]):
            h[a] = 0
            for b in above[a]:
                K = (-1)**(rk[b]-rk[a])*sum(
                    v*x**(rk[z]-rk[a]) for z,v in mu[a].items() if z&b == z)
                assert K % (x-1) == 0
                h[a] += (K//(x-1))*h[b]
        assert h[0] == sum(v*x**i for i,v in enumerate(H))
    print("direct check", F, k, R, "rank counts",
          tuple(sum(rk[a]==j for a in flats) for j in range(R+1)),
          "H ascending", H, flush=True)

direct_check(1, 5)
direct_check(2, 6)

blocks = list(product((2,3,4), (2,3,8,31,256)))
families = [F for m in (2,3) for F in combinations_with_replacement(blocks,m)]
families.sort(key=lambda F: -max(q for d,q in F)/min(q for d,q in F))
by_rank, by_blocks, certs = Counter(), Counter(), Counter()
mixed = simple = tested = 0
margin = None
for F in families:
    for k in range(1,6):
        rows = lower_rows(F,k)
        for R in range(5, len(rows)+1):
            H = finish(rows, R)
            g = gamma(H)
            cert = certificate(g)
            neg = sum(m*(v[0]-v[1]) for m,d,v in cert)
            pos = sum(m*(v[1]-v[2]) for m,d,v in cert)
            assert sum(m*d for m,d,v in cert) == len(g)-1
            if neg != len(g)-1 or pos:
                import sympy as sp
                x = sp.Symbol("x")
                p = sp.Poly.from_list(list(reversed(H)), x, domain=sp.ZZ)
                factors = p.sqf_list()[1]
                real = sum(m*f.count_roots(-sp.oo,sp.oo) for f,m in factors)
                print("FAIL (dimension,field), k,R =", F,k,R,
                      "H ascending", H, "gamma", g, "gamma certificate", cert,
                      "H degree", p.degree(), "H nonreal deficit", p.degree()-real,
                      flush=True)
                raise SystemExit
            minus_one = R-1-2*(len(g)-1)
            simple += int(minus_one <= 1 and all(m == 1 for m,d,v in cert))
            mixed += int(len({q for d,q in F}) > 1)
            tested += 1
            by_rank[R] += 1
            by_blocks[len(F)] += 1
            certs[(len(g)-1,cert,minus_one)] += 1
            if len(g)==3:
                a,b,c = g
                num, den = b*b-4*a*c, b*b
                if margin is None or num*margin[1] < den*margin[0]:
                    z = gcd(num,den)
                    margin = (num//z,den//z,F,k,R,g)
            if F == ((2,2),(2,256)) and k==1 and R==5:
                print("contrast sample", F,k,R,"H ascending",H,
                      "gamma",g,"certificate",cert,flush=True)

print("families",len(families),"tested",tested,"mixed-field",mixed,"simple H",simple)
print("by blocks",sorted(by_blocks.items()),"by rank",sorted(by_rank.items()))
print("gamma degree / (multiplicity, factor degree, Sturm variations) / multiplicity at -1 / count")
for key,n in sorted(certs.items()):
    print(*key,n)
print("minimum quadratic discriminant divided by squared linear coefficient:",
      "(numerator, denominator, blocks, k, R, gamma) =",margin)
```
