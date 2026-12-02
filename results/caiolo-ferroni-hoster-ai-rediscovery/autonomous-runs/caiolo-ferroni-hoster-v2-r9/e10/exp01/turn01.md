```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, gcd
from importlib.util import find_spec

@cache
def gb(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q, n-1, k-1) + q**k * gb(q, n-1, k)

def make_lattice(q, m, b, ell):
    Q = q**m
    rk = {(a,c): min(a,c+ell) for c in range(b+1)
          for a in range(c,m*c+1) if a-c < ell or a == m*c}
    types = sorted(rk, key=rk.get, reverse=True)

    @cache
    def upper(F, U):
        a,c = F
        u,d = U
        if d < c or u-a < d-c:
            return 0
        outer = gb(Q,b-c,d-c)
        if u == m*d:
            return outer
        return outer * sum(gb(Q,d-c,j-c) * (-1)**(d-j)
                           * Q**comb(d-j,2) * gb(q,m*j-a,u-a)
                           for j in range(c,d+1))

    top = (m*b,b)
    r = rk[top]
    H = {top: [1]}
    for F in types:
        if F == top:
            continue
        s = rk[F]
        # (-x)^(r-s) - W_(r-s) = W_(r-s-1).
        p = [(-1)**(r-s-1)]*(r-s)
        for U, h in H.items():
            k = rk[U]-s
            if U == top or k <= 0:
                continue
            n = upper(F,U)
            if not n:
                continue
            v = n*(-1)**(k+1)
            for i, z in enumerate(h):
                term = v*z
                for j in range(i,i+k+1):
                    p[j] += term
        assert p == p[::-1]
        H[F] = p
    return rk, upper, H[(0,0)]

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    c = gcd(*p)
    return [v//c for v in p]

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a]
    while b:
        chain.append(b)
        s, c = (1 if b[-1]>0 else -1), abs(b[-1])
        while len(a) >= len(b):
            k, t = len(a)-len(b), a[-1]*s
            a = primitive([c*z-(t*b[i-k] if i>=k else 0)
                           for i,z in enumerate(a)])
        a,b = b,[-z for z in a]
    def var(seq):
        signs = [z>0 for z in seq if z]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (len(chain[-1])-1,
            var([p[-1]*(-1)**(len(p)-1) for p in chain]),
            var([p[0] for p in chain]))

def binary_spaces_6():
    # Coordinates are three pairs representing 1, omega; omega^2=omega+1.
    def omega(x):
        return ((x & 21)<<1) ^ ((x & 42)>>1) ^ (x & 42)
    def span(rows):
        v = {0}
        for z in rows:
            v |= {x^z for x in v}
        return v
    spaces = []
    for a in range(7):
        for piv in combinations(range(6),a):
            free = [(i,j) for i,p in enumerate(piv)
                    for j in range(p+1,6) if j not in piv]
            for bits in range(1<<len(free)):
                rows = [1<<p for p in piv]
                for k,(i,j) in enumerate(free):
                    if bits>>k & 1:
                        rows[i] |= 1<<j
                U = span(rows)
                C = span(rows+[omega(z) for z in rows])
                c = (len(C).bit_length()-1)//2
                assert len(C) == 4**c
                spaces.append((sum(1<<x for x in U),U,C,(a,c)))
    assert len({z[0] for z in spaces}) == len(spaces) == 2825
    return spaces

def direct_check(spaces, ell):
    rk, upper, H = make_lattice(2,2,3,ell)
    flats = []
    for mask,U,C,F in spaces:
        a,c = F
        s = min(a,c+ell)
        # Test all single-element rank increments, not the flat-type criterion.
        flat = all(min(a+1,c+ell+int(x not in C)) > s
                   for x in range(1,64) if x not in U)
        assert flat == (F in rk)
        if flat:
            flats.append((s,mask,F))
    flats.sort(reverse=True)
    by_rank = Counter(s for s,_,_ in flats)
    r = flats[0][0]
    flags = []
    for i,(s,mask,F) in enumerate(flats):
        observed = Counter()
        chains = Counter({0:1})
        for j in range(i):
            t,vmask,U = flats[j]
            if mask & vmask != mask:
                continue
            observed[U] += 1
            if t < r:
                bit = 1<<(t-1)
                for S,n in flags[j].items():
                    chains[S|bit] += n
        assert all(observed[U] == upper(F,U) for U in rk if U != F)
        flags.append(chains)
    beta = [flags[-1][i] for i in range(1<<(r-1))]
    for j in range(r-1):
        for S in range(len(beta)):
            if S & (1<<j):
                beta[S] -= beta[S^(1<<j)]
    g = [0]*((r-1)//2+1)
    for S in range(1<<(r-2)):
        if not (S & (S<<1)):
            g[S.bit_count()] += beta[(len(beta)-1)^S]
    assert g == gamma(H)
    print("direct (2,2,3,%d)"%ell, "rank sizes", list(sorted(by_rank.items())),
          "H ascending", H, "G ascending", g, "(gcd degree,V(-inf),V(0))", sturm(g))

spaces = binary_spaces_6()
for ell in (2,1):
    direct_check(spaces,ell)
for m,b in ((3,3),(3,4),(4,3)):
    for ell in sorted({i for c in range(1,b) for delta in (-1,0,1)
                       if 0 < (i:=(m-1)*c+delta) < (m-1)*b}):
        g = gamma(make_lattice(2,m,b,ell)[2])
        print("switch probe", (2,m,b,ell), "deg",len(g)-1,"Sturm",sturm(g))
print("optional arithmetic backends", {p:find_spec(p) is not None for p in ("flint","gmpy2")})
```
