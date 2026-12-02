```python
from math import comb
import sympy as sp

def add_window(a, b, k, c):
    # a += c*(1+x+...+x^k)*b, ascending coefficients
    s = 0
    for j in range(len(b) + k):
        if j < len(b):
            s += b[j]
        if j > k:
            s -= b[j-k-1]
        a[j] += c*s

def endpoints(R):
    # n = number of legs not represented in the starting flat.
    # Q starts at the tip with r-n whole legs; P at a partial transversal.
    # Solve W H = Y[:,top]. The top term alone gives (-1)^(d+1)[d]_x.
    Q, P = {}, [{}, {}]
    for n in range(2, R+1):
        q = [(-1)**n]*(n-1)
        for k in range(1, n-1):
            add_window(q, Q[n-k], k, (-1)**(k+1)*comb(n,k))
        Q[n] = q
        for e in (0, 1):
            p = [(-1)**(n+1)]*n
            for k in range(1, n-1):
                add_window(p, P[e][n-k], k, (-1)**(k+1)*comb(n,k)*2**k)
            for k in range(n-1):
                add_window(p, Q[n-k], k+1, (-1)**k*comb(n,k))
            # Each eligible old odd coatom becomes n eligible new coatoms
            # when all transversals are relaxed.
            add_window(p, [1], n-1, (-1)**n * 2**(n-1) * (n if e else 1))
            P[e][n] = p
    return P

def literal_rank7(h):
    r = 7
    v = 2**r-1
    cols = [1 << i for i in range(r)] + [v ^ (1 << i) for i in range(r)] + [v]
    N = 1 << len(cols)
    basis = [()] * N
    rk = [0]*N
    for m in range(1, N):
        b = m & -m
        B = basis[m^b]
        a = cols[b.bit_length()-1]
        for u in B:
            a = min(a, a^u)
        basis[m] = tuple(sorted((*B, a), reverse=True)) if a else B
        rk[m] = len(basis[m])
    del basis
    # Lex-first odd bit string is 0000001 (shift the last leg).
    C = (1 << (r-1))-1 | (1 << (2*r-1))
    assert rk[C] == r-1
    rk[C] += h
    bits = [1 << i for i in range(len(cols))]
    flats = {m for m in range(N)
             if all((m & b) or rk[m|b] > rk[m] for b in bits)}
    H, mu = {0:[1]}, {0:{0:1}}
    for t in sorted(flats-{0}, key=rk.__getitem__):
        # Gather chi^rev_{f,t} = sum_{f<=w<=t} mu(f,w) x^(rk(w)-rk(f)).
        coeff = {}
        w = (t-1) & t
        while True:
            if w in flats:
                for f, z in mu[w].items():
                    if f not in coeff:
                        coeff[f] = [0]*(rk[t]-rk[f]+1)
                    coeff[f][rk[w]-rk[f]] += z
            if not w:
                break
            w = (w-1) & t
        mu[t] = {t:1}
        ht = [0]*rk[t]
        for f, a in coeff.items():
            mu[t][f] = a[-1] = -sum(a)
            k = rk[t]-rk[f]
            prefix = 0
            for j in range(k):
                prefix += a[j]
                qj = (-1)**(k+1)*prefix  # [(chi^rev)^sgn/(x-1)]_j
                for i, z in enumerate(H[f]):
                    ht[i+j] += z*qj
        H[t] = ht
    return [sum(rk[m] == j for m in flats) for j in range(r+1)], H[N-1]

def gamma(a):
    d = len(a)-1
    rem = a[:]
    g = []
    for j in range(d//2+1):
        v = rem[j]
        g.append(v)
        for k in range(d-2*j+1):
            rem[j+k] -= v*comb(d-2*j,k)
    assert not any(rem)
    return g

t = sp.Symbol("t")
def interlacer(g0, g1):
    m = len(g0)-1
    polys = [sp.Poly.from_list(g[::-1], t, domain=sp.ZZ) for g in (g0,g1)]
    assert all(p.degree() == m and p.LC() > 0 and p.eval(0) > 0 for p in polys)
    for eps in (None, sp.Rational(1, 2**(2*m+8)), sp.Rational(1, 2**(5*m+10))):
        I = [p.intervals(eps=eps) for p in polys]
        if any(len(row) != m or any(k != 1 or b > 0 for (a,b),k in row) for row in I):
            return None
        points = []
        for j in range(m-1):
            lo = max(row[j][0][1] for row in I)
            hi = min(row[j+1][0][0] for row in I)
            if lo > hi:
                break
            z = sp.Rational(lo.p+hi.p, lo.q+hi.q)
            if not all((-1)**(m-j-1)*p.eval(z) > 0 for p in polys):
                break
            points.append(z)
        if len(points) == m-1:
            return points
    return None

R = 40
P0, P1 = endpoints(R)
A = [1]
passed = []
for r in range(2, R+1):
    A = [(k+1)*(A[k] if k < len(A) else 0)
         + (r-k)*(A[k-1] if k else 0) for k in range(r)]
    assert all(b-a == 2**(r-1)*z for a,b,z in zip(P0[r],P1[r],A))
    if r < 7:
        continue
    if r == 7:
        for h in (0,1):
            counts, H = literal_rank7(h)
            assert H == [a+h*z for a,z in zip(P0[r],A)]
            print("literal r=7 h=", h, "flats by rank", counts, "H ascending", H, flush=True)
        print("r=7 gamma(base), gamma(single increment)", gamma(P0[r]), gamma(A), flush=True)
    g0, g1 = gamma(P0[r]), gamma(P1[r])
    pts = interlacer(g0, g1)
    if pts is None:
        print("needs discriminant or finer isolation: r =", r, "base =", g0,
              "increment =", gamma(A), flush=True)
        break
    passed.append(r)
    if r in (7,8):
        print("r =", r, "common separators", pts, flush=True)
print("strict common interlacer certified at ranks", passed, flush=True)
```
