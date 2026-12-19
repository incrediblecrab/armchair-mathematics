```python
from itertools import permutations
from collections import Counter
from math import comb
import sympy as S
from sympy.polys.rings import ring

R, q, t = ring("q,t", S.ZZ)
N = 4
lam = (4, 3, 1, 0)
targets = [(3, 3, 1, 1), (3, 2, 2, 1), (2, 2, 2, 2)]
delta = (3, 2, 1, 0)

def parts(n, bound, slots):
    if slots == 0:
        if n == 0:
            yield ()
        return
    for v in range(min(n, bound), -1, -1):
        for tail in parts(n-v, v, slots-1):
            yield (v,) + tail

def eigen(nu):
    return sum((q**v * t**u for v, u in zip(nu, delta)), R.zero)

# Multiply the first Macdonald difference-operator eigen-equation by
# the Vandermonde, then take the coefficient of x^(nu+delta).
alt = [(p, (-1)**sum(p[i] < p[j] for i in range(N) for j in range(i+1, N)))
       for p in permutations(delta)]
E = eigen(lam)
c = R.one
for i, row in enumerate(lam):
    for j in range(1, row+1):
        leg = sum(v >= j for v in lam[i+1:])
        c *= 1 - q**(row-j)*t**(leg+1)

J = {}
for nu in parts(8, 8, N):
    if nu > lam:
        continue
    diag = off = R.zero
    for p, sign in alt:
        beta = tuple(nu[i]+delta[i]-p[i] for i in range(N))
        if min(beta) < 0:
            continue
        shape = tuple(sorted(beta, reverse=True))
        assert shape >= nu
        w = sign*(sum((q**v*t**u for v, u in zip(beta, p)), R.zero)-E)
        if shape == nu:
            diag += w
        elif shape in J:
            off += w*J[shape]
    assert diag == eigen(nu)-E
    J[nu] = c if nu == lam else (-off).exquo(diag)
    assert diag*J[nu]+off == 0

def hall_entry(mu):
    # Paper (2.18): process donors right-to-left, after all their
    # incoming transfers. Pair h_beta against the monomial expansion of J.
    terms = {mu: R.one}
    for j in range(N-1, 0, -1):
        for i in range(j):
            out = {}
            for beta, weight in terms.items():
                for r in range(beta[j]+1):
                    b = list(beta)
                    b[i] += r
                    b[j] -= r
                    b = tuple(b)
                    u = (t-1)*t**(r-1) if r else R.one
                    out[b] = out.get(b, R.zero) + weight*u
            terms = out
    return sum((v*J.get(tuple(sorted(b, reverse=True)), R.zero)
                for b, v in terms.items()), R.zero)

x = S.symbols("x")
for mu in targets:
    F = hall_entry(mu)
    G = F.exquo((1-t)**4)
    terms = [(i, j, int(v)) for (i, j), v in G.items()]
    D = max(j for i, j in F.keys())
    A = max(i for i, j in F.keys())
    K = max(D, 10)+1
    print("\nmu =", mu, "deg(q,t) =", (A, D), flush=True)
    print("G = F/(1-t)^4 =", S.factor(G.as_expr()), flush=True)
    assert all(i > 0 for i, j, v in terms)

    def coef(k, d):
        return sum(v*comb(d-i*k-j+3, 3) for i, j, v in terms if i*k+j <= d)

    for k in range(11, K):
        top = max(i*k+j for i, j, v in terms)
        vals = [coef(k, d) for d in range(top+5)]
        assert vals[-4:] == [0]*4
        nz = [d for d, v in enumerate(vals) if v]
        neg = [(d, v) for d, v in enumerate(vals) if v < 0]
        print("direct", k, "support endpoints", (nz[0], nz[-1]),
              "min nonzero", min(vals[d] for d in nz), "negative count", len(neg))
        if neg:
            print("witness", (mu, k, *neg[0]), "signed terms",
                  [(i,j,v,comb(neg[0][0]-i*k-j+3,3)) for i,j,v in terms
                   if i*k+j <= neg[0][0]])
            break

    degrees, root_counts = Counter(), Counter()
    negatives = []
    example = None
    for a in range(A+1):
        for h in range(-1, D+1):
            # For k>=K the active terms are fixed; x=k-K.
            diffs = [coef(K+s, a*(K+s)+h) for s in range(4)]
            expr = 0
            for r in range(4):
                expr += diffs[0]*S.prod(x-j for j in range(r))/S.factorial(r)
                diffs = [b-u for u,b in zip(diffs,diffs[1:])]
            P = S.Poly(expr, x, domain=S.QQ)
            assert P.eval(4) == coef(K+4, a*(K+4)+h)
            if P.is_zero:
                degrees["zero"] += 1
                continue
            degrees[int(P.degree())] += 1
            if P.degree() == 3 and example is None:
                example = (a, h, S.factor(P.as_expr()))
            tests = {0}
            roots = P.intervals(eps=S.Rational(1, 4))
            root_counts[sum(1 for (l,u), mult in roots if u >= 0)] += 1
            for (l,u), mult in roots:
                # Include integers on either side of, and inside, each
                # isolating interval, hence in every populated sign interval.
                tests.update(range(max(0, int(S.floor(l))-1), int(S.ceiling(u))+2))
            for z in sorted(tests):
                if P.eval(z) < 0:
                    k = K+z
                    d = a*k+h
                    negatives.append((k,d,a,h,int(P.eval(z))))
    print("boundary k >=", K, "degree histogram", dict(degrees),
          "nonzero polynomials by # root intervals meeting x>=0", dict(root_counts),
          "negative samples", len(negatives), "example (a,h,P(k-K))", example,
          flush=True)
    if negatives:
        k,d,a,h,v = min(negatives)
        print("witness", (mu,k,d,v), "signed terms",
              [(i,j,w,comb(d-i*k-j+3,3)) for i,j,w in terms if i*k+j <= d])
```
