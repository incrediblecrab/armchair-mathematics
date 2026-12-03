```python
from collections import Counter, defaultdict
from math import comb, factorial, gcd
import sympy as sp

t = sp.Symbol("t")

def singleton(P):
    Q = defaultdict(int)
    for (x, y, z), c in P.items():
        if x:
            Q[x-1, y+1, z+1] += x*c
        if y:
            Q[x+1, y-1, z+1] += y*c
        if z:
            Q[x+1, y+1, z-1] += z*c
    return Q

def block(P, r):
    Q = defaultdict(int)
    for alpha, c in P.items():
        n = sum(alpha)
        extensions = 0
        for h0 in range(r+1):
            for h1 in range(r-h0+1):
                h = (h0, h1, r-h0-h1)
                b = tuple(v+r-2*k for v, k in zip(alpha, h))
                if min(b) < 0:
                    continue
                A, B, C = (comb(v+k, k) for v, k in zip(b, h))
                u, v, w = (comb(j+k-1, k-1) if k else 0 for j, k in zip(b, h))
                det = A*B*C - A*v*w - B*u*w - C*u*v - 2*u*v*w
                assert det >= 0
                if det:
                    Q[b] += c*det
                    extensions += det
        assert extensions*(n+2*r) == n*comb(n+2*r, r)
    return Q

def slice_coeffs(P, N, i):
    m, e = divmod(N, 2)
    return [P.get((2*i+1-e, 2*j+e, 2*(m-i-j)+e), 0)
            for j in range(m-i+1)]

def poly(c):
    return sp.Poly.from_list(c[::-1], gens=t, domain=sp.ZZ)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [x//g for x in p]

def sturm(c):
    p = primitive(c[:])
    q = primitive([j*p[j] for j in range(1, len(p))])
    chain = [p]
    while q:
        chain.append(q)
        if len(q) == 1:
            break
        r = p[:]
        while len(r) >= len(q):
            shift = len(r)-len(q)
            lead = r[-1] if q[-1] > 0 else -r[-1]
            r = [abs(q[-1])*x for x in r]
            for k, x in enumerate(q):
                r[shift+k] -= lead*x
            r = primitive(r)
        p, q = q, [-x for x in r]
    return chain

def certificate(c):
    chain = sturm(c)
    if len(chain[-1]) > 1:
        H = poly(c).sqf_part()
        chain = sturm([int(x) for x in reversed(H.all_coeffs())])
    def variations(negative):
        signs = [(1 if p[-1] > 0 else -1) *
                 (-1 if negative and len(p) % 2 == 0 else 1) for p in chain]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return len(chain[0])-1, variations(True), variations(False)

prefix = {}
P = {(1, 0, 0): 1}
for a in range(1, 32):
    P = singleton(P)
    if a in (15, 23, 31):
        assert sum(P.values()) == factorial(a)
        prefix[a] = P

pairs = []
counts, roots, degrees = Counter(), Counter(), Counter()
repeated = deficits = 0
for a in (15, 23, 31):
    for r in (3, 7, 11, 15):
        P = block(prefix[a], r)
        for s in (0, 1, 2):
            N = a+r+2*s
            m = N//2
            Q = singleton(P)
            for i in range(1, m-7):
                key = (a, r, s, i)
                F = slice_coeffs(P, N, i)
                L = slice_coeffs(P, N, i-1)
                d = m-i+1
                B = [(d-j)*L[j]+(j+1)*L[j+1] for j in range(d)]
                G = [(2*i+1)*f+2*b for f, b in zip(F, B)]
                assert G == slice_coeffs(Q, N+1, i)
                assert G == G[::-1] and min(G) > 0
                h, vm, vp = certificate(G)
                counts[a] += 1
                roots[a] += vm-vp
                degrees[len(G)-1] += 1
                repeated += h != len(G)-1
                if vm-vp < h:
                    deficits += 1
                    print("COUNTEREXAMPLE (a,r,s,i), ascending G, deg H, V-, V+:",
                          key, G, h, vm, vp, flush=True)
                if key == (15, 3, 0, 1):
                    print("Example (a,r,s,i), ascending G, deg H, V-, V+:",
                          key, G, h, vm, vp, flush=True)
                pairs.append((key, F, B))
            if s < 2:
                P = singleton(Q)

print("Prescribed sums: cases by a", dict(counts), "distinct real zeros by a",
      dict(roots), "degree range", (min(degrees), max(degrees)),
      "nonsquarefree", repeated, "Sturm deficits", deficits, flush=True)

def reciprocal_quotient(c):
    # After removing 1+t in odd degree, write c(t)=t^k R(t+1/t).
    assert c == c[::-1] and c[0] > 0
    if len(c) % 2 == 0:
        q = [c[0]]
        for x in c[1:-1]:
            q.append(x-q[-1])
        assert q[-1] == c[-1]
        c = q
    v = c[:]
    k = len(c)//2
    R = [0]*(k+1)
    for j in range(k, -1, -1):
        R[j] = v[k+j]
        for l in range(j+1):
            v[k+j-2*l] -= R[j]*comb(j, l)
    assert not any(v)
    return poly(R)

def root_order(A, B, upper=None):
    intervals = sp.intervals([A.as_expr(), B.as_expr()], sup=upper)
    totals = [0, 0]
    gap = 0
    for _, mult in intervals:
        for j in (0, 1):
            totals[j] += mult.get(j, 0)
        gap = max(gap, abs(totals[0]-totals[1]))
    return totals == [A.degree(), B.degree()], gap

# A common interlacer exists iff both inputs are real-rooted and their
# cumulative root counts never differ by more than one off the roots.
gaps = Counter()
first_failure = None
for key, F, B in pairs:
    A, C = reciprocal_quotient(F), reciprocal_quotient(B)
    real, gap = root_order(A, C, upper=-2)
    if not real or A.eval(-2) == 0 or C.eval(-2) == 0:
        real, gap = root_order(poly(F), poly(B))
    # Otherwise the roots below -1 have the quotient order, those above
    # -1 have its reverse, and the optional root at -1 belongs to both.
    gaps[gap if real else "nonreal input"] += 1
    if (not real or gap > 1) and first_failure is None:
        first_failure = (key, real, gap)
print("F_i versus B_d F_(i-1): maximum cumulative root-count gaps",
      dict(gaps), "first incompatible pair", first_failure)
```
