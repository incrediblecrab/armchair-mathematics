```python
from functools import cache
from math import comb
import sympy as sp

y, v = sp.symbols("y v")

def gamma(d, r, q, n):
    B = [[1]]
    for a in range(1, d + 1):
        p = B[-1]
        B.append([1] + [p[i] + q**(a-i)*p[i-1] for i in range(1, a)] + [1])

    @cache
    def flags(a, b, mask):
        if not mask:
            return 1
        h = mask.bit_length()
        rest = mask ^ (1 << (h-1))
        return sum(B[a][h-j] * (n if (b,j) == (2,1) else 1)
                   * flags(h-j, j, rest)
                   for j in range(max(0, h-a), min(b, h)+1))

    full = (1 << (r-1)) - 1
    beta = [flags(d, 2, t) for t in range(full+1)]
    flags.cache_clear()
    for i in range(r-1):
        bit = 1 << i
        for t in range(full+1):
            if t & bit:
                beta[t] -= beta[t ^ bit]
    g = [0] * ((r-1)//2 + 1)
    for s in range(1 << (r-2)):
        if not s & (s << 1):
            g[s.bit_count()] += beta[full ^ s]
    return g

def powers(values):
    # Recover monomial coefficients from p(0),...,p(D) via forward differences.
    a, f, row = [], 1, list(values)
    while row:
        c, rem = divmod(row[0], f)
        assert not rem
        a.append(c)
        f *= len(a)
        row = [b-a0 for a0,b in zip(row, row[1:])]
    p = []
    for i in reversed(range(len(a))):
        out = [a[i]] + [0]*len(p)
        for j,c in enumerate(p):
            out[j] -= i*c
            out[j+1] += c
        p = out
    return p

def ev(p, t):
    z = 0
    for c in reversed(p):
        z = z*t+c
    return z

def poly(cs, var):
    return sp.Poly.from_list(list(reversed(cs)), var, domain=sp.ZZ)

def sturm(g):
    h = g.sqf_part()
    seq = h.sturm()
    def variations(signs):
        signs = [s for s in signs if s]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    left = variations([sp.sign(p.LC())*(-1)**p.degree() for p in seq])
    right = variations([sp.sign(p.eval(0)) for p in seq])
    return h.degree(), left, right

def summary(C):
    a = [z for row in C for z in row]
    return (len(a), sum(z > 0 for z in a), sum(z < 0 for z in a))

def run(d, r):
    k, m = (r-1)//2, comb(d, 2)
    # Every projected PG flag refines to a full flag, so its q-degree is <= m.
    # A descending chain enters line rank 1 at most once, so n-degree is <= 1.
    samples = [[gamma(d,r,q,n) for q in range(2, 3+m)] for n in (3,4)]
    A = [powers([g[i] for g in samples[0]]) for i in range(k+1)]
    B = [powers([b[i]-a[i] for a,b in zip(*samples)]) for i in range(k+1)]
    def pencil(q):
        return [ev(p,q-2) for p in A], [ev(p,q-2) for p in B]
    def G(q,n):
        a,b = pencil(q)
        return poly([s+(n-3)*t for s,t in zip(a,b)], y)
    assert list(reversed(G(m+5, m+6).all_coeffs())) == gamma(d,r,m+5,m+6)
    base = G(2,3)
    print("d,r =", d,r, "G(2,3) ascending =", list(reversed(base.all_coeffs())),
          "squarefree degree,V(-inf),V(0) =", sturm(base), flush=True)

    # disc_y(G) has total degree 2k-2 in the coefficients of G.
    e = 2*k-2
    def discr_row(q):
        a,b = pencil(q)
        vals = []
        for j in range(e+1):
            p = poly([s+j*t for s,t in zip(a,b)], y)
            assert p.degree() == k
            vals.append(int(p.discriminant()))
        return powers(vals)
    rows = [discr_row(q) for q in range(2, 3+e*m)]
    D = [powers(col) for col in zip(*rows)]
    assert [ev(p,e*m+1) for p in D] == discr_row(3+e*m)
    print("In u=q-2,v=n-3: (#coeffs,#positive,#negative)",
          "disc", summary(D), "gamma0", summary([A[0],B[0]]),
          "leading gamma", summary([A[k],B[k]]),
          "disc at origin", D[0][0], flush=True)

    if d == 6:
        for q in (2,3,11,101):
            delta = poly(discr_row(q),v)
            ivals = delta.intervals(eps=sp.Rational(1,32))
            print("q =", q, "all discriminant root isolators in n (with multiplicity):",
                  [((lo+3,hi+3),mu) for (lo,hi),mu in ivals],
                  "sign at n=3:", sp.sign(delta.eval(0)), flush=True)

    boundary = [A[0], B[0], A[k], B[k]]
    if (summary(D)[2] == 0 and D[0][0] > 0 and summary(boundary)[2] == 0
        and A[0][0] > 0 and A[k][0] > 0 and sturm(base) == (k,k,0)):
        print("CERTIFIED entire real quadrant q>=2,n>=3: degree fixed, no zero root,"
              " positive discriminant, root count constant from (2,3).", flush=True)
        return

    qs = sorted({q for q in range(2,257) if len(sp.factorint(q)) == 1}
                | {512,1024,4096,65536,65537,1048576})
    exceptional = []
    for q in qs:
        a,b = pencil(q)
        assert a[0]>0 and a[-1]>0 and b[0]>=0 and b[-1]>=0
        delta = poly(discr_row(q),v)
        assert not delta.is_zero
        cand = {3,q+1}
        if not all(c >= 0 for c in delta.all_coeffs()) or delta.eval(0) == 0:
            ivals = delta.intervals(eps=sp.Rational(1,8), inf=0)
            if ivals:
                exceptional.append((q, [((lo+3,hi+3),mu) for (lo,hi),mu in ivals]))
            for (lo,hi),mu in ivals:
                for n in range(int(sp.floor(lo))+2, int(sp.ceiling(hi))+5):
                    if n>=3:
                        cand.add(n)
        for n in sorted(cand):
            p = G(q,n)
            degree,L,R = sturm(p)
            if L-R < degree:
                print("COUNTEREXAMPLE d,r,q,n =", (d,r,q,n), "exact G =", p.as_expr(),
                      "squarefree degree,V(-inf),V(0) =", (degree,L,R),
                      "discriminant =", p.discriminant(), flush=True)
                assert list(reversed(p.all_coeffs())) == gamma(d,r,q,n)
                return
    print("All integers n>=3 pass at", len(qs), "field sizes. Number of q with"
          " discriminant roots in admissible real n:", len(exceptional),
          "first isolators:", exceptional[:3], flush=True)

for d,r in [(6,7),(7,9),(9,11)]:
    run(d,r)
```
