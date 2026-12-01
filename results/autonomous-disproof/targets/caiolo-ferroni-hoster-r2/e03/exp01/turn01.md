```python
from math import comb
from fractions import Fraction
import sympy as S

x, t, A = S.symbols("x t A")

# Propositions 4.6–4.7: for rank gap e, use (-1)^(e+1)[e+1]_x
# for an augmented row, and (-1)^(e+1)[e]_x for the final Chow row.
def row(k, terms, final=False):
    out = [0] * (k + 1 - final)
    for i, count, poly in terms:
        e = k - i
        weight = count if e % 2 else -count
        for j, c in enumerate(poly):
            for h in range(e + 1 - final):
                out[j + h] += weight * c
    return out

def histogram(r, q, K, a):
    ordinary = comb(q*q, r-1) - a*comb(q, r-1) - (K-a)*r
    assert min(ordinary, a, K-a) >= 0
    return [(r-1, ordinary), (r, K-a), (q, a)]

def chow_gamma(r, q, K, a):
    F = [[1]]
    def subsets(n, k):
        return [(i, comb(n, i), F[i]) for i in range(k)]
    for k in range(1, r-1):
        F.append(row(k, subsets(k, k)))
    terms = subsets(q*q, r-1)
    for s, m in histogram(r, q, K, a):
        terms.append((r-1, m, row(r-1, subsets(s, r-1))))
    h = row(r, terms, final=True)
    residual, g = h[:], []
    for j in range((r-1)//2 + 1):
        g.append(residual[j])
        for k in range(r-2*j):
            residual[j+k] -= g[j]*comb(r-1-2*j, k)
    assert not any(residual)
    return h, g

# Independent flag-count computation, Theorem 4.9.
def flag_gamma(r, q, K, a):
    hist = histogram(r, q, K, a)
    def chains(n, ranks):
        v = 1
        for k in ranks:
            v *= comb(n, k)
            n = k
        return v
    beta = []
    for mask in range(1 << (r-1)):
        ranks = [k for k in range(r-1, 0, -1) if mask & (1 << (k-1))]
        if ranks and ranks[0] == r-1:
            beta.append(sum(m*chains(s, ranks[1:]) for s, m in hist))
        else:
            beta.append(chains(q*q, ranks))
    for j in range(r-1):
        bit = 1 << j
        for mask in range(len(beta)):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0]*((r-1)//2 + 1)
    for mask in range(1 << (r-2)):
        if not (mask & (mask << 1)):
            g[mask.bit_count()] += beta[(len(beta)-1) ^ mask]
    return g

def poly(cs, var):
    return S.Poly.from_list(list(reversed(cs)), var, domain=S.ZZ)

def sturm_certificate(p):
    def primitive(f):
        return f.clear_denoms(convert=True)[1].primitive()[1].to_field()
    f = primitive(p.sqf_part())
    seq = [f, primitive(f.diff())]
    while seq[-1].degree() > 0:
        seq.append(primitive(-seq[-2].rem(seq[-1])))
    def variations(values):
        signs = [S.sign(v) for v in values if v]
        return sum(i != j for i, j in zip(signs, signs[1:]))
    return (f.degree(),
            variations([(-1)**z.degree()*z.LC() for z in seq]),
            variations([z.TC() for z in seq]),
            variations([z.LC() for z in seq]))

def integer_samples(intervals, K):
    samples = set()
    def gap(lo, hi):
        first = max(0, int(S.floor(lo))+1)
        last = min(K, int(S.ceiling(hi))-1)
        if first <= last:
            samples.add((first+last)//2)
    prev = -1
    for (lo, hi), _ in intervals:
        if hi < 0 or lo > K:
            continue
        gap(prev, lo)
        samples.update(range(max(0, int(S.ceiling(lo))),
                             min(K, int(S.floor(hi)))+1))
        prev = hi
    gap(prev, K+1)
    return sorted(samples)

total = 0
for r in (9, 11):
    d = (r-1)//2
    best = None
    endpoint_polys = []
    for q in (17, 31, 101):
        N = q**(r-1)
        for K in (N, N//2):
            total += K+1
            g0 = chow_gamma(r, q, K, 0)[1]
            gK = chow_gamma(r, q, K, K)[1]
            assert min(g0+gK) > 0
            assert all((v-u) % K == 0 for u,v in zip(g0,gK))
            b = [(v-u)//K for u,v in zip(g0,gK)]
            def gamma(a):
                return [u+a*v for u,v in zip(g0,b)]
            for a in (0, K//3, K):
                assert gamma(a) == flag_gamma(r, q, K, a)
            endpoint_polys.extend([poly(g0,t), poly(gK,t)])

            # Exact minimum Kurtz slack on the entire real interval.
            for j in range(1,d):
                c0 = g0[j]**2 - 4*g0[j-1]*g0[j+1]
                c1 = 2*g0[j]*b[j] - 4*(g0[j-1]*b[j+1]+b[j-1]*g0[j+1])
                c2 = b[j]**2 - 4*b[j-1]*b[j+1]
                at = [0, K]
                if c2 > 0 and 0 < -c1 < 2*c2*K:
                    at.append(Fraction(-c1, 2*c2))
                for a in at:
                    item = (c0+a*(c1+a*c2), q, K, j, a)
                    if best is None or item < best:
                        best = item

            # Disc_t has degree <= 2d-2 in a; all interpolation nodes
            # have full t-degree since the leading coefficient is positive.
            vals = [(i, poly(gamma(i),t).discriminant()) for i in range(2*d-1)]
            D = S.Poly(S.interpolate(vals,A), A, domain=S.ZZ)
            assert D.eval(K) == poly(gK,t).discriminant()
            L = S.Poly(g0[-1]+A*b[-1], A, domain=S.ZZ)
            assert not D.is_zero
            eps = S.Rational(1,4)
            disc_iso = D.intervals(eps=eps)
            cuts = (D.primitive()[1]*L.primitive()[1]).sqf_part().intervals(eps=eps)
            inside = [I for I,m in cuts if I[1]>=0 and I[0]<=K]
            samples = integer_samples(cuts,K)
            certs = set()
            for a in samples:
                h,g = chow_gamma(r,q,K,a)
                assert g == gamma(a)
                cert = sturm_certificate(poly(h,x))
                certs.add(cert)
                sf, vm, vz, vp = cert
                if vm-vp < sf or vm-vz < sf:
                    print("CANDIDATE", (r,q,K,a), "H ascending", h,
                          "(sqfree degree,V(-inf),V(0),V(+inf))", cert)
            print("pencil", (r,q,"full" if K==N else "half"),
                  "disc degree", D.degree(),
                  "distinct disc roots left/in/right",
                  (sum(I[1]<0 for I,m in disc_iso),
                   sum(I[1]>=0 and I[0]<=K for I,m in disc_iso),
                   sum(I[0]>K for I,m in disc_iso)),
                  "LC root relative to [0,K]",
                  ("none" if not b[-1] else
                   "left" if Fraction(-g0[-1],b[-1])<0 else
                   "right" if Fraction(-g0[-1],b[-1])>K else "inside"),
                  "interior/boundary isolators", inside, "Sturm", sorted(certs))
            if q==17 and K==N:
                print("example Gamma(0 parameter), slope:", g0, b)
    print("rank",r,"minimum continuous Kurtz slack (value,q,K,j,a):", best)

    # Look for a short sign certificate shared by all six pencils of this rank.
    roots = [p.intervals(eps=S.Rational(1,10**7)) for p in endpoint_polys]
    if all(len(rr)==d and all(m==1 for I,m in rr) for rr in roots):
        sep = []
        for j in range(d-1):
            lo = max(rr[j][0][1] for rr in roots)
            hi = min(rr[j+1][0][0] for rr in roots)
            for den in range(1,4097):
                s = S.Rational(S.ceiling(hi*den)-1, den)
                if lo < s < hi:
                    sep.append(s)
                    break
        if len(sep)==d-1:
            margins = [min(p.LC() for p in endpoint_polys)]
            for j,s in enumerate(sep,1):
                margins.append(min((-1)**(d-j)*s.q**d*p.eval(s)
                                   for p in endpoint_polys))
            margins.append(min(p.TC() for p in endpoint_polys))
            assert min(margins)>0
            print("rank",r,"common separators",sep,"scaled sign minima",margins)
print("total integer parameter tuples", total)
```
