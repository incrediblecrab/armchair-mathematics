```python
from math import factorial, gcd
from itertools import accumulate
from collections import Counter
from time import monotonic
import sympy as S

N = 35
start = monotonic()
x = S.symbols("x")

# C[a][u][v]: append one coordinate, using prefix sums for its two signs.
C = [[[int(u == v == 0) for v in range(N)] for u in range(N)]]
for a in range(1, N + 1):
    old = C[-1]
    cols = [0] * N
    new = []
    for row in old:
        left = 0
        out = []
        for v, c in enumerate(row):
            out.append(c + left + cols[v])
            cols[v] += c
            left += c
        new.append(out)
    C.append(new)

def level(n):
    d = n - 1
    base = list(accumulate(C[n][m][m] for m in range(n)))
    cuts = [[0] * n for _ in range(n)]
    for a in range(2, n):
        diff = [0] * (n + 1)
        A, B = C[a], C[n-a]
        for m in range(1, n):
            first = 0
            for u in range(m // 2 + 1, m + 1):
                for v in range(m-u+1, u+1):
                    c = A[u][v] * B[m-u][m-v] * (1 if u == v else 2)
                    first += c
                    diff[min(n, u+v)] -= c
            diff[m] += first
        cuts[a] = list(accumulate(diff))[:n]
    return base, cuts

def transform(vals):
    # Newton interpolation, then x=2t. Before taking parity signs,
    # coeff represents 2^d d! H((x-1)/2), in ascending powers.
    d = len(vals) - 1
    row, term, coeff = list(vals), [1], [0] * (d+1)
    scale = 2**d * factorial(d)
    for k in range(d+1):
        for j, b in enumerate(term):
            coeff[j] += scale * row[0] * b
        if k != d:
            h = 2*k + 1
            term = [p-h*q for p, q in zip([0]+term, term+[0])]
            row = [v-u for u, v in zip(row, row[1:])]
            scale //= 2*(k+1)
    assert not any(coeff[(d+1)%2::2])
    return tuple((-1)**j * coeff[d-2*j] for j in range(d//2+1))

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

def primitive(v):
    g = gcd(*v)
    return tuple(a//g for a in v) if g else tuple(v)

def strict(p, q, d):
    # Negative Euclidean remainders. Parity makes each quotient linear.
    # A full chain of positive leading coefficients certifies strict interlacing.
    assert p[0] > 0 and q[0] > 0
    while d > 1:
        a, b = p[0], q[0]
        g = gcd(a, b)
        a, b = a//g, b//g
        r = [a*(q[j] if j < len(q) else 0)-b*p[j] for j in range(1, len(p))]
        if r[0] <= 0:
            return False
        p, q, d = q, primitive(r), d-1
    return True

def poly(v, d):
    return S.Poly.from_dict({(d-2*j,): c for j, c in enumerate(v)}, x, domain=S.ZZ)

def real_count(f):
    return sum(int(k)*int(h.count_roots(-S.oo, S.oo)) for h,k in f.sqf_list()[1])

def inspect(p, q, d, part, child, vals):
    P, Q = poly(p,d), poly(q,d-1)
    cp, cq = real_count(P), real_count(Q)
    if (cp,cq) != (d,d-1):
        print("OFF-LINE", part, child, "degrees", (d,d-1),
              "Sturm real counts with multiplicity", (cp,cq),
              "H(0..d)", vals, "primitive P,Q", p,q, flush=True)
        return "off"
    G = P.gcd(Q)
    pp, qq = P.exquo(G), Q.exquo(G)
    if G.degree():
        vp = tuple(int(pp.nth(j)) for j in range(pp.degree(),-1,-2))
        vq = tuple(int(qq.nth(j)) for j in range(qq.degree(),-1,-2))
        if strict(vp,vq,pp.degree()):
            return "weak"
    W = P.diff()*Q - P*Q.diff()
    def witness(z):
        w = W.eval(z)
        if w < 0:
            print("COUNTEREXAMPLE", part, "deletion", child,
                  "Sturm real counts", (cp,cq), "primitive P,Q in x=2t", p,q,
                  "H(0..d)", vals, "x", z, "t", z/2, "W(x)", w, flush=True)
            return True
        return False
    if witness(S.Integer(0)):
        return "hit"
    for bits in (24, 60, 150):
        for (lo, hi), mult in qq.intervals(eps=S.Rational(1,2**bits)):
            if hi < 0:
                continue
            mid = (lo+hi)/2
            for j in range(bits+1):
                den = 2**j
                k = int(S.floor(mid*den))
                if any(witness(S.Rational(num,den)) for num in (k,k+1)):
                    return "hit"
    # Exact fallback: sign is constant between consecutive real roots of W.
    roots = W.intervals(eps=S.Rational(1,1000))
    for ((_,b),_), ((c,_),_) in zip(roots,roots[1:]):
        if b < c and witness((b+c)/2):
            return "hit"
    raise AssertionError(("unresolved pair",part,child))

prev = {(1,): (1,)}
total = weak = off = 0
for n in range(2,N+1):
    base, cuts = level(n)
    b = transform(base)
    cc = [transform(v) for v in cuts]
    current = {}
    for part in partitions(n,n-1):
        if monotonic()-start > 255:
            print("Time stop; completed through n =",n-1,
                  "; at n =",n,"completed",len(current),"pairs; total",total,
                  "weak",weak,"off",off, flush=True)
            raise SystemExit
        mult = [(a,k) for a,k in Counter(part).items() if a > 1]
        p = primitive([z-sum(k*cc[a][j] for a,k in mult) for j,z in enumerate(b)])
        child = tuple(sorted(((part[0]-1,) if part[0]>1 else ()) + part[1:], reverse=True))
        q = prev[child]
        if not strict(p,q,n-1):
            vals = [z-sum(k*cuts[a][j] for a,k in mult) for j,z in enumerate(base)]
            result = inspect(p,q,n-1,part,child,vals)
            if result == "hit":
                print("Earlier pairs examined:",total,"including off-line:",off,flush=True)
                raise SystemExit
            weak += result == "weak"
            off += result == "off"
            if off == 1 and result == "off":
                print("First exact failure of (i); stopping for certificate review.",flush=True)
                raise SystemExit
        current[part] = p
        total += 1
    prev = current
    print("n",n,"pairs",len(current),"cumulative",total,"weak",weak,
          "off",off,"seconds",round(monotonic()-start,1),flush=True)
```
