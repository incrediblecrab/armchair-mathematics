```python
from functools import cache
from itertools import combinations
from math import comb, lcm, prod
from fractions import Fraction

M = 20
I = (0, 1, 2, 3, 4)
all_J = list(combinations(range(25), 5))

def vand(J):
    return prod(y - x for x, y in combinations(J, 2))

W = lcm(*(vand(J) for J in all_J))
# Pack a whole homogeneous layer by setting a=Q*t, b=t. Before
# normalization, forward differences amplify coefficients by at most 2^40.
bound = 120 * comb(145, M) * 29**M
bits = (W * bound).bit_length() + 43
Q = 1 << bits

def unpack(z, m):
    out = []
    for _ in range(m + 1):
        c = z & (Q - 1)
        if c >= Q // 2:
            c -= Q
        out.append(c)
        z = (z - c) >> bits
    assert z == 0 and out == out[::-1]
    return out

@cache
def moment(n):
    p = [1] + [0] * M
    for h in range(1, n):
        w = h * Q + n - h
        for d in range(min(h, M), 0, -1):
            p[d] += w * p[d - 1]
    return tuple(p)

tab = [moment(n) for n in range(29)]
F = []
while tab:
    F.append(tab[0])
    tab = [tuple(y - x for x, y in zip(a, b)) for a, b in zip(tab, tab[1:])]
for n, f in enumerate(F):
    assert not any(f[:(n + 1) // 2])

@cache
def alternant(K):
    # Row differencing has determinant one. Column Newton interpolation
    # then gives det[F_(i+k)] as the coefficient of det[binom(j,k)].
    r = len(K)
    if not r:
        return (1,) + (0,) * M
    ans = [0] * (M + 1)
    for p, k in enumerate(K):
        T = K[:p] + K[p+1:]
        tmin = (sum(T) + (r-1)*(r-2)//2 + 1)//2
        n = r - 1 + k
        if tmin + (n+1)//2 > M:
            continue
        prev = alternant(T)
        sign = (-1)**(r-1-p)
        for h in range((n+1)//2, min(M-tmin, max(n-1, 0))+1):
            c = sign * F[n][h]
            if c:
                for s in range(tmin, M-h+1):
                    ans[h+s] += c * prev[s]
    return tuple(ans)

def direct(J, m):
    # Independent Laplace expansion using only the original products (8.1).
    @cache
    def sub(T):
        if not T:
            return (1,) + (0,) * m
        out = [0] * (m + 1)
        for p, j in enumerate(T):
            a = moment(len(T)-1+j)
            b = sub(T[:p] + T[p+1:])
            sign = (-1)**(len(T)-1-p)
            for d in range(m + 1):
                out[d] += sign * sum(a[h]*b[d-h] for h in range(d+1))
        return tuple(out)
    return sub(J)[m]

def gaps(J):
    return (J[0],) + tuple(y-x-1 for x, y in zip(J, J[1:]))

def columns(g):
    return tuple(i + sum(g[:i+1]) for i in range(5))

def test(m):
    L = 2*(m-10)
    N = L+4
    Js = [J for J in all_J if J[-1] <= N]
    ix = {J:i for i, J in enumerate(Js)}
    vals = [0] * len(Js)
    basis_counts = [0, 0, 0]  # negative, zero, positive; u <= v
    for i, K in enumerate(Js):
        if sum(K) <= L+10:
            vals[i] = alternant(K)[m]
            for c in unpack(vals[i], m)[:m//2+1]:
                basis_counts[1+(c>0)-(c<0)] += 1

    # Exterior power of the bidiagonal factorization of the Pascal matrix.
    # This evaluates all interpolated alternants on the entire gap simplex.
    edges = [[] for _ in range(N+1)]
    for i, J in enumerate(Js):
        for p, j in enumerate(J):
            if j and (not p or j > J[p-1]+1):
                edges[j].append((i, ix[J[:p]+(j-1,)+J[p+1:]]))
    for stage in range(1, N+1):
        for j in range(N, stage-1, -1):
            for i, k in edges[j]:
                vals[i] += vals[k]
    del edges

    for i, J in enumerate(Js):
        for u, c in enumerate(unpack(vals[i], m)[:m//2+1]):
            if c < 0:
                assert unpack(direct(J, m), m)[u] == c
                print("COUNTEREXAMPLE", I, J, "x,a,b exponents",
                      10+sum(J)-m, u, m-u, "coefficient", c, flush=True)
                return False
        vals[i] *= W // vand(J)

    # In each gap coordinate, change evaluations to forward differences at 0.
    gs = [gaps(J) for J in Js]
    for h in range(5):
        by_depth = [[] for _ in range(L+1)]
        for i, (J, g) in enumerate(zip(Js, gs)):
            if g[h]:
                prev = J[:h] + tuple(j-1 for j in J[h:])
                by_depth[g[h]].append((i, ix[prev]))
        for stage in range(1, L+1):
            for depth in range(L, stage-1, -1):
                for i, k in by_depth[depth]:
                    vals[i] -= vals[k]

    counts = [0, 0, 0]
    minpos = None
    negatives = []
    zero_gaps = set()
    for g, z in zip(gs, vals):
        for u, c in enumerate(unpack(z, m)[:m//2+1]):
            counts[1+(c>0)-(c<0)] += 1
            if c > 0 and (minpos is None or c < minpos):
                minpos = c
            elif c < 0 and len(negatives) < 3:
                negatives.append((g, u, str(Fraction(c, W))))
            elif c == 0:
                zero_gaps.add(g)

    def evaluate(g):
        return sum(z * prod(comb(x, k) for x, k in zip(g, beta))
                   for beta, z in zip(gs, vals) if all(k <= x for k, x in zip(beta, g)))

    g = (1, 2, 1, 1, L-4)  # |g|=L+1, not used for interpolation
    J = columns(g)
    ref = direct(J, m)
    assert evaluate(g)*vand(J) == W*ref
    print("m", m, "L", L, "gap points", len(Js),
          "alternant(-,0,+)", basis_counts, "Newton(-,0,+)", counts,
          "smallest positive normalized difference", str(Fraction(minpos,W)) if minpos else None,
          "first zero gap indices", sorted(zero_gaps, key=lambda a:(sum(a),a))[:8],
          "first negative differences", negatives,
          "direct off-simplex J", J, "x,a,b exponents",
          (10+sum(J)-m, m//2, m-m//2), "coefficient", unpack(ref,m)[m//2],
          flush=True)

    if negatives and basis_counts[0]:
        probes = {(0,)*h + (k,) + (0,)*(4-h)
                  for h in range(5) for k in (L+1, 2*L, 4*L)}
        probes.update({(k,)*5 for k in (L//2, L, 2*L)})
        for g in sorted(probes):
            J = columns(g)
            # Use individual integer differences here: large extrapolation
            # arguments need not satisfy the packing bound.
            for u in range(m//2+1):
                numer = sum(unpack(z,m)[u] * prod(comb(x,k) for x,k in zip(g,beta))
                            for beta,z in zip(gs,vals)
                            if all(k<=x for k,x in zip(beta,g)))
                if numer < 0:
                    c, rem = divmod(numer*vand(J), W)
                    assert rem == 0
                    # Recompute without packing, at m+1 shape evaluations.
                    import sympy as sp
                    t, a = sp.symbols("t a")
                    def at(s):
                        @cache
                        def entry(n):
                            p = [1]+[0]*m
                            for h in range(1,n):
                                for d in range(min(m,h),0,-1):
                                    p[d] += (h*s+n-h)*p[d-1]
                            return p
                        @cache
                        def minor(T):
                            if not T:
                                return [1]+[0]*m
                            out = [0]*(m+1)
                            for p,j in enumerate(T):
                                e, b = entry(len(T)-1+j), minor(T[:p]+T[p+1:])
                                for d in range(m+1):
                                    out[d] += (-1)**(len(T)-1-p)*sum(e[h]*b[d-h] for h in range(d+1))
                            return out
                        return minor(J)[m]
                    poly = sp.Poly(sp.interpolate([(s,at(s)) for s in range(m+1)],a),a)
                    assert poly.nth(u) == c
                    print("COUNTEREXAMPLE", I, J, "x,a,b exponents",
                          10+sum(J)-m,u,m-u,"coefficient",c,flush=True)
                    return False
        print("No negative values on",len(probes),"additional gap probes",flush=True)
    return True

for m in (17, 14, 15, 16, 18, 19, 20):
    if not test(m):
        break
```
