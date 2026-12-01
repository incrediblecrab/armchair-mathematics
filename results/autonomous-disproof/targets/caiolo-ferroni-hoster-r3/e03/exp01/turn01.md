```python
from functools import lru_cache
from math import comb, factorial
from collections import Counter
import sympy as sp

# A flat type is (line trace, projective dimension, contains b, new label).
# Line traces: 0=empty, 1={a}, 2=one of the m other atoms, 3=whole line.
lr = (0, 1, 1, 2)
states = [(i, k, b, e) for i in range(4) for k in range(8)
          for b in range(2) if b <= k and k <= 6+b
          for e in range(2) if not e or (i in (0, 2) and not b)]
def rank(F):
    i, k, b, e = F
    return lr[i] + k + e
states.sort(key=rank, reverse=True)

@lru_cache(None)
def gaussian(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

@lru_cache(None)
def edges(q):
    rows = []
    for u, F in enumerate(states):
        i, k, b, e = F
        row = []
        for v, U in enumerate(states[:u]):
            j, l, c, f = U
            d = rank(U)-rank(F)
            if d <= 0 or l < k or b > c:
                continue
            if not (i == j or i == 0 or j == 3):
                continue
            if e and not f and not (j in (1, 3) and c):
                continue
            total = gaussian(7-k, l-k, q)
            through_b = total if b else gaussian(6-k, l-k-1, q)
            n = through_b if c else total-through_b
            if n:
                row.append((v, d, (-1)**d * n, i == 0 and j == 2, not e and f))
        rows.append(row)
    return rows

def direct(m, q, t):
    # Solve A H*=T down the top column, with A_d=(-1)^d(1+...+x^d).
    h = []
    for F, row in zip(states, edges(q)):
        R = 9-rank(F)
        p = [0]*R + [(-1)**R]
        for v, d, n, use_m, use_t in row:
            n *= (m if use_m else 1)*(t if use_t else 1)
            for k, a in enumerate(h[v]):
                w = n*a
                for l in range(k, k+d+1):
                    p[l] -= w
        if R:
            assert p.pop() == 0
            assert p == p[::-1]
        h.append(p)
    assert states[-1] == (0, 0, 0, 0)
    H = h[-1]
    p = H.copy()
    g = []
    for k in range(5):
        a = p[k]
        g.append(a)
        for j in range(9-2*k):
            p[j+k] -= a*comb(8-2*k, j)
    assert not any(p)
    assert g[0] == m*(1+t)*q**21
    return tuple(g), tuple(H)

def interp(values):
    # Ordinary coefficients at origin from values at 0,1,...,n.
    a = list(values)
    d = []
    while a:
        v, rem = divmod(a[0], factorial(len(d)))
        assert rem == 0
        d.append(v)
        a = [y-x for x,y in zip(a,a[1:])]
    p = [d.pop()]
    for k in reversed(range(len(d))):
        p = [d[k]-k*p[0]] + [x-k*y for x,y in zip(p,p[1:])] + [p[-1]]
    return p

def ev(p, x):
    s = 0
    for a in reversed(p):
        s = s*x+a
    return s

# On any chain the factor m can occur once and the factor t can occur once.
# A projective dimension step k->l costs at most (l-k)(7-l) in q-degree;
# summing along any chain gives at most 21. These are interpolation bounds.
corners = {(i,j): [direct(2+i, 2+s, j)[0] for s in range(22)]
           for i in range(2) for j in range(2)}
C = {(i,j,k): interp([g[k] for g in corners[i,j]])
     for i in range(2) for j in range(2) for k in range(5)}

@lru_cache(None)
def pencil(m,q):
    u, s = m-2, q-2
    g, v = [], []
    for k in range(5):
        a, b, c, d = (ev(C[i,j,k], s) for i,j in [(0,0),(1,0),(0,1),(1,1)])
        g.append(a+u*(b-a))
        v.append(c-a+u*(d-b-c+a))
    return tuple(g), tuple(v)

def specialize(g,v,t):
    return tuple(a+t*b for a,b in zip(g,v))

def disc(g):
    e,d,c,b,a = g
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    D, rem = divmod(4*I**3-J**2,27)
    assert not rem
    return D

for m,q,t in [(2,2,2),(11,27,19),(37,257,73),(65537,65536,1009)]:
    assert direct(m,q,t)[0] == specialize(*pencil(m,q),t)

z, T = sp.symbols("z T")
def poly(v, x):
    return sp.Poly.from_list(list(reversed(v)), x, domain=sp.ZZ)

def sturm(v):
    P = poly(v,z).sqf_part()
    chain = P.sturm()
    def variations(signs):
        signs = [s for s in signs if s]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    left = variations([sp.sign(s.LC())*(-1)**s.degree() for s in chain])
    right = variations([sp.sign(s.TC()) for s in chain])
    return int(P.degree()), left, right

g,v = pencil(2,2)
print("At m=q=2: G0 =", g, "G1-G0 =", v, flush=True)
print("base disc, Sturm (sqf degree,V(-inf),V(0)) =", disc(g), sturm(g), flush=True)
assert disc(g) == poly(g,z).discriminant()

# Try to isolate the critical t-set simultaneously for ALL m,q, rather than
# merely on a grid. Use ordinary monomials in u=m-2, s=q-2, t (not a fit).
def signstats(coeff):
    pos = [a for a in coeff.values() if a > 0]
    neg = [(k,a) for k,a in coeff.items() if a < 0]
    deg = tuple(max(k[i] for k,a in coeff.items() if a) for i in range(3))
    return {"degrees(u,s,t)":deg, "positive":len(pos), "negative":len(neg),
            "constant":coeff[0,0,0], "min_positive":min(pos) if pos else None,
            "first_negative":neg[:1]}

def gamma_coeff(k):
    out = {}
    for s in range(22):
        a,b,c,d = (C[i,j,k][s] for i,j in [(0,0),(1,0),(0,1),(1,1)])
        out[0,s,0], out[1,s,0] = a,b-a
        out[0,s,1], out[1,s,1] = c-a,d-b-c+a
    return out

LC, TC = gamma_coeff(4), gamma_coeff(0)
print("quartic leading coefficient:", signstats(LC), flush=True)
print("quartic constant coefficient:", signstats(TC), flush=True)

# The binary quartic discriminant has coefficient-degree 6, so its degrees
# in (u,s,t) are bounded by (6,126,6).
Ds = {}
for u in range(7):
    for t in range(7):
        Ds[u,t] = interp([disc(specialize(*pencil(2+u,2+s),t)) for s in range(127)])
Du = {(s,t): interp([Ds[u,t][s] for u in range(7)])
      for s in range(127) for t in range(7)}
D = {}
for u in range(7):
    for s in range(127):
        for t,a in enumerate(interp([Du[s,j][u] for j in range(7)])):
            D[u,s,t] = a
print("quartic discriminant:", signstats(D), flush=True)
print("positive discriminant coefficient counts by t-degree:",
      sorted(Counter(t for (u,s,t),a in D.items() if a > 0).items()), flush=True)
assert sum(D.values()) == disc(direct(3,3,1)[0])
assert sum(a*9**u*25**s*19**t for (u,s,t),a in D.items()) == disc(direct(11,27,19)[0])

if all(min(P.values()) >= 0 and P[0,0,0] > 0 for P in [D,LC,TC]):
    print("GLOBAL: no nonnegative t zeros of disc, LC, or TC anywhere on m,q>=2.")
    print("One connected parameter region; its integer base Sturm certificate:", sturm(g))
else:
    # Isolate all critical values for each pair. With intervals narrower than
    # one, the neighboring integers sample every cell that contains an integer,
    # including every integral boundary. Recompute any failure without interpolation.
    ms = [2,3,4,8,31,257,4096,65537]
    qs = [2,3,4,7,16,101,1024,65537,2**31]
    summary, certificates = Counter(), Counter()
    for m in ms:
        for q in qs:
            a,b = pencil(m,q)
            dc = interp([disc(specialize(a,b,i)) for i in range(7)])
            assert ev(dc,11) == disc(specialize(a,b,11))
            tests = {0,1}
            boundaries = []
            for name,co in [('disc',dc),('LC',[a[-1],b[-1]]),('TC',[a[0],b[0]])]:
                P = poly(co,T)
                assert not P.is_zero
                if all(c >= 0 for c in co) and co[0] > 0:
                    continue
                for (lo,hi),mult in P.intervals(inf=0,eps=sp.Rational(1,4)):
                    boundaries.append((name,lo,hi,mult))
                    tests.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
            summary[len(boundaries)] += 1
            if boundaries:
                print("critical t:",m,q,boundaries,flush=True)
            for t in sorted(tests):
                p = specialize(a,b,t)
                cert = sturm(p)
                certificates[cert] += 1
                if cert[1]-cert[2] != cert[0] and p[0] != 0:
                    exact,H = direct(m,q,t)
                    assert exact == p
                    print("FAILURE: (m,q,t), gamma, H*, direct H* Sturm:",
                          (m,q,t),exact,H,sturm(H),flush=True)
                    raise SystemExit
    print("pairs by nonnegative critical-value count:",dict(summary))
    print("integer cell/boundary Sturm certificates:",dict(certificates))
```
