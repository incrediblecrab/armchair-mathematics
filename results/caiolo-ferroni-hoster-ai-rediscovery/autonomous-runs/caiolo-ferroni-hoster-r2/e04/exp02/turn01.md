```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
import sympy as sp

# Coefficients are in ascending order. From Definitions 2.4, 2.8, 3.1,
# F = H* Z^{-1}, Z_uv = (-x)^e, has inverse entries (-1)^e [e+1]_x.
# Thus the last gap contributes (-1)^(e+1) [e+1]_x to F, or [e]_x with
# the same sign to H*. Here [q]_x = 1 + ... + x^(q-1).
def add_gap(out, p, e, multiplicity, top=False):
    if not multiplicity:
        return
    assert e > 0
    q = e if top else e + 1
    w = multiplicity if e % 2 else -multiplicity
    window = 0
    for i in range(len(p) + q - 1):
        if i < len(p):
            window += p[i]
        if i >= q:
            window -= p[i-q]
        out[i] += w * window

@cache
def boolean(d):
    if d == 0:
        return (1,)
    out = [0] * (d+1)
    for i in range(d):
        add_gap(out, boolean(i), d-i, comb(d,i))
    return tuple(out)

@cache
def product(d, m):
    # F of B_d x L(U_{m-1,m}). A proper uniform flat of size h has
    # Boolean lower interval; the full uniform flat retains the circuit.
    rank = d + m - 1
    out = [0] * (rank+1)
    for i in range(d+1):
        for h in range(m-1):
            add_gap(out, boolean(i+h), rank-i-h, comb(d,i)*comb(m,h))
        if i < d:
            add_gap(out, product(i,m), d-i, comb(d,i))
    return tuple(out)

def chow(abc, k):
    n = sum(abc)
    r = n-3
    lines = Counter(abc)
    lines[3] += k
    out = [0] * r
    for j in range(4,n+1):
        count = comb(n,j) - sum(
            mult * (comb(s,j) + (n-s)*comb(s,j-1))
            for s,mult in lines.items()
        )
        assert count >= 0
        add_gap(out, boolean(n-j), j-3, count, top=True)
    for s,mult in lines.items():
        for j in range(3,s+1):
            add_gap(out, product(s-j,n-s), j-2, mult*comb(s,j), top=True)
    assert out == out[::-1]
    # Independent constant check: T_M(1,0) = T_N(0,1), obtained by
    # counting the independent sets of sizes 0,1,2,3 in N.
    assert out[0] == comb(n-1,3) - sum(mult*comb(s,3) for s,mult in lines.items())
    return tuple(out)

def gamma(h):
    D = len(h)-1
    rem = list(h)
    g = []
    for i in range(D//2+1):
        c = rem[i]
        g.append(c)
        for j in range(D-2*i+1):
            rem[i+j] -= c * comb(D-2*i,j)
    assert not any(rem) and g[0] > 0 and g[-1] > 0
    return tuple(g)

grid = sorted({-Fraction(m,16)*Fraction(2)**e
               for e in range(-48,13) for m in range(16,32)})

@cache
def weights(d, t):
    return tuple(t.numerator**i * t.denominator**(d-i) for i in range(d+1))

@cache
def value(g, t):
    return sum(a*b for a,b in zip(g,weights(len(g)-1,t)))

def separators(polys):
    d = len(polys[0])-1
    sign = (-1)**d  # at -infinity
    runs = [[]]
    for t in grid + [Fraction(0)]:
        v = value(polys[0], t)
        s = (v > 0) - (v < 0)
        if not s or any(s*value(p,t) <= 0 for p in polys[1:]):
            continue
        if s != sign:
            sign = s
            runs.append([])
        runs[-1].append(t)
    if len(runs) != d+1:
        return None
    sep = tuple(min(run, key=lambda t: abs(t.numerator)+t.denominator)
                for run in runs[1:-1])
    assert len(sep) == d-1
    return sep

def margins(polys, sep):
    d = len(polys[0])-1
    answer = [min(p[-1] for p in polys)]
    answer += [min((-1)**(d-i)*value(p,t) for p in polys)
               for i,t in enumerate(sep,1)]
    answer.append(min(p[0] for p in polys))
    assert min(answer) > 0
    return answer

x = sp.Symbol("x")
def sturm_h(h):
    f = sp.Poly.from_list(list(reversed(h)), x, domain=sp.ZZ).sqf_part()
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        b = seq[-1]
        # Positive-leading divisor makes pseudo-remainder scaling positive.
        rem = -seq[-2].prem(b if b.LC() > 0 else -b)
        assert not rem.is_zero
        seq.append(rem.primitive()[1])
    def variations(vals):
        signs = [1 if a > 0 else -1 for a in vals if a != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    V = (variations([p.LC()*(-1)**p.degree() for p in seq]),
         variations([p.nth(0) for p in seq]),
         variations([p.LC() for p in seq]))
    return f.degree(), V

for n in (18,24,30):
    rows = []
    slopes = set()
    for a in range(3,n//3+1):
        for b in range(a,(n-a)//2+1):
            abc = (a,b,n-a-b)
            K = a*b
            g0, gK = (gamma(chow(abc,k)) for k in (0,K))
            assert all((v-u)%K == 0 for u,v in zip(g0,gK))
            slope = tuple((v-u)//K for u,v in zip(g0,gK))
            slopes.add(slope)
            mid = K//2
            assert gamma(chow(abc,mid)) == tuple(u+mid*v for u,v in zip(g0,slope))
            rows.append((abc,K,g0,gK))
    polys = tuple(g for _,_,u,v in rows for g in (u,v))
    print("n, rank, pencils, integer tuples, distinct slopes:",
          n, n-3, len(rows), sum(K+1 for _,K,_,_ in rows), len(slopes))
    assert len(slopes) == 1
    slope = next(iter(slopes))
    print("slope signs:", tuple((z>0)-(z<0) for z in slope))
    sep = separators(polys)
    if sep is not None:
        print("rank-wide separators:", tuple(map(str,sep)))
        print("signed integer minima (leading, separators, constant):", margins(polys,sep))
    else:
        grouped = Counter()
        sturm_counts = Counter()
        for abc,K,g0,gK in rows:
            sep = separators((g0,gK))
            if sep is not None:
                margins((g0,gK),sep)
                grouped[tuple(map(str,sep))] += 1
                continue
            for k in range(K+1):
                h = chow(abc,k)
                deg,V = sturm_h(h)
                sturm_counts[(deg,V)] += 1
                if V[0]-V[2] < deg:
                    print("COUNTEREXAMPLE:", abc,k,"H* ascending:",h,
                          "square-free degree, variations at -inf,0,+inf:",deg,V)
                else:
                    assert V[0]-V[1] == deg
        print("per-pencil separator certificates:",dict(grouped))
        print("fallback square-free H* Sturm counts:",dict(sturm_counts))
    if n == 18:
        print("balanced n=18 gamma at k=0:",rows[-1][2])
        print("n=18 gamma change per added triple:",slope)
```
