```python
from functools import cache
from fractions import Fraction
from math import comb, factorial, gcd
import sympy as sp

t = sp.Symbol("t")
pairs = [(d, k) for d in range(4, 8) for k in (1, 2, 3) if d+k >= 7]
fields = (2, 3, 4, 5, 7, 9, 16)

# Boolean augmented polynomials, via the binomial Eulerian formula.
A, B = [[1]], [[1]]
for n in range(1, 11):
    prev = A[-1]
    A.append([(h+1)*(prev[h] if h < len(prev) else 0)
              + (n-h)*(prev[h-1] if h else 0) for h in range(n)])
    b = [1] + [0]*n
    for i in range(1, n+1):
        for h, z in enumerate(A[i]):
            b[h+1] += comb(n, i)*z
    B.append(b)

@cache
def family(k, q):
    v = [(q**j-1)//(q-1) for j in range(8)]
    G, T = [], []
    for j in range(8):
        G.append([1 if i in (0, j) else G[j-1][i-1]+q**i*G[j-1][i]
                  for i in range(j+1)])
        T.append([comb(v[j], s)-sum(G[j][i]*T[i][s] for i in range(j))
                  for s in range(7+k)])
    rank = [min(v[j], j+k) for j in range(8)]
    F, mu, out = [[1]], [1], {}
    for j in range(1, 8):
        r = rank[j]
        lower = [(G[j][i], rank[i], F[i], mu[i]) for i in range(j)]
        for i in range(j+1):
            # All original projective flats are in the first class.
            for s in range(i, min(i+k, v[i])):
                if T[i][s]:
                    lower.append((G[j][i]*T[i][s], s, B[s], (-1)**s))
        f, h = [0]*(r+1), [0]*r
        for count, a, fa, _ in lower:
            delta = r-a
            assert delta > 0 and count > 0
            c = (-1)**(delta+1)*count
            for b, z in enumerate(fa):
                w = c*z
                for l in range(delta):
                    f[b+l] += w
                    h[b+l] += w
                f[b+delta] += w
        F.append(f)
        mu.append(-sum(n*m for n, _, _, m in lower))
        assert h[0] == (-1)**r*mu[j] and h == h[::-1] and f == f[::-1]
        D = r-1
        gamma = []
        for i in range(D//2+1):
            gamma.append(h[i]-sum(z*comb(D-2*a, i-a)
                                  for a, z in enumerate(gamma)))
        assert all(h[b] == sum(z*comb(D-2*a, b-a)
                               for a, z in enumerate(gamma) if a <= b <= D-a)
                   for b in range(r))
        out[j] = tuple(gamma), tuple(h)
    return out

def variations(signs):
    signs = [z for z in signs if z]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm_negative(P):
    S = P.sqf_part().sturm()
    vminus = variations([int(sp.sign(p.LC()))*(-1)**p.degree() for p in S])
    vzero = variations([int(sp.sign(p.eval(0))) for p in S])
    return vminus, vzero

ratios, gaps = [], []
for d, k in pairs:
    local = []
    for q in fields:
        g, h = family(k, q)[d]
        P = sp.Poly.from_list(list(g[::-1]), t, domain=sp.QQ)
        a, b = sturm_negative(P)
        if a-b != P.sqf_part().degree():
            print("DEFICIT", (d,k,q), "H ascending", h, "Gamma", g,
                  "squarefree degree and variations", P.sqf_part().degree(), a, b)
            raise SystemExit
        assert min(g) > 0 and a-b == P.degree()
        I = [(-hi, -lo) for (lo, hi), m in
             reversed(P.intervals(eps=sp.Rational(1, 10**14))) if m == 1]
        assert len(I) == P.degree()
        for i, ((l,u), (L,U)) in enumerate(zip(I, I[1:])):
            key = (d,k,q,i+1)
            rec = (L/u, U/l, key, (l,u,L,U))
            ratios.append(rec)
            local.append(rec)
            gaps.append((L-u,U-l,key,(l,u,L,U)))
    z = min(local)
    print("grid", (d,k), "7 full-degree Sturm counts;", "smallest adjacent ratio",
          z[2][2:], float(z[0]))

def print_best(label, records):
    z, runner = sorted(records)[:2]
    print(label, "certified unique:", z[1] < runner[0],
          "(d,k,q,one-based index)", z[2],
          "metric bounds x 10^10", sp.floor(z[0]*10**10), sp.ceiling(z[1]*10**10))
    print("root magnitudes, outward endpoints x 10^10",
          [int(fun(y*10**10)) for y,fun in zip(z[3],(sp.floor,sp.ceiling)*2)])
    d,k,q,_ = z[2]
    print("Gamma, H ascending", family(k,q)[d])
print_best("closest by ratio", ratios)
print_best("closest by difference", gaps)

# Recover the entire polynomial in u=q-(k+1) over Q.  For j>=2
# the q-degree is at most (j-1)(j+k-1): a Gaussian choice of an
# i-flat costs i(j-i) degrees, and the Boolean counts inside cost
# at most (i-1)(i+k-1). The same bound propagates through F_i.
def shifted_rows(d, k):
    n = (d-1)*(d+k-1)
    values = [family(k,k+1+j)[d][0] for j in range(n+2)]
    width = len(values[0])
    rows = [[0]*width for _ in range(n+1)]
    fall = [1]
    scale = factorial(n)
    for m in range(n+1):
        w = [z*(scale//factorial(m)) for z in values[0]]
        for j,c in enumerate(fall):
            for i,z in enumerate(w):
                rows[j][i] += c*z
        fall = [(fall[j-1] if j else 0) - m*(fall[j] if j < len(fall) else 0)
                for j in range(len(fall)+1)]
        values = [tuple(y-x for x,y in zip(l,h)) for l,h in zip(values, values[1:])]
    assert values == [(0,)*width]
    probe = n+9
    assert [sum(row[i]*probe**j for j,row in enumerate(rows)) for i in range(width)] == [
        scale*z for z in family(k,k+1+probe)[d][0]]
    return [tuple(x//gcd(*r) for x in r) if any(r) else tuple(r) for r in rows]

def ev(row, p, b):
    # b^deg Gamma(-p/b)
    n = len(row)-1
    return sum(z*(-p)**i*b**(n-i) for i,z in enumerate(row))

def certificate(rows, small):
    g = len(rows[0])-1
    if not all(row[0] >= 0 and row[-1] >= 0 for row in rows):
        return None
    if min(rows[0][0], rows[0][-1]) <= 0:
        return None
    @cache
    def sign_at(f):
        p,b = f.numerator, f.denominator
        v = ev(rows[0],p,b)
        s = (v>0)-(v<0)
        if (s and all(s*ev(row,p,b) > 0 for row in small)
                and all(s*ev(row,p,b) >= 0 for row in rows[1:])):
            return s
        return 0
    for height in (5,10,20,40,80,160):
        pool = sorted({Fraction(p,b) for b in range(1,height)
                       for p in range(1,height+1-b)})
        selected = []
        for f in pool:
            if sign_at(f) == (-1)**(len(selected)+1):
                selected.append(f)
                if len(selected) == g-1:
                    return selected
    return None

for d,k in pairs:
    rows = shifted_rows(d,k)
    small = [family(k,q)[d][0] for q in fields if q < k+1]
    cuts = certificate(rows,small)
    print("symbolic", (d,k), "q-degree", len(rows)-1,
          "primitive leading Gamma row", rows[-1],
          "cuts including small fields", [str(f) for f in cuts] if cuts else None)
    if cuts:
        print("minimum signed primitive-row evaluations at 0, cuts, leading-t",
              [min(row[0] for row in rows)] +
              [min((-1)**i*ev(row,f.numerator,f.denominator) for row in rows)
               for i,f in enumerate(cuts,1)] + [min(row[-1] for row in rows)])
    elif small:
        print("cuts for q>=k+1 alone:", certificate(rows,[]))
```
