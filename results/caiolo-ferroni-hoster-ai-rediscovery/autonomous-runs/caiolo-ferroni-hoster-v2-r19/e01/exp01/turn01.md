```python
from math import comb, factorial
from collections import defaultdict
from sympy import Poly, Rational, symbols, factorint
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, u, n = ring("u,n", ZZ)
q = u + 2
z = symbols("z")

def gamma_family(r):
    # G[c,a] counts a-dimensional subspaces of a c-dimensional space.
    G = {(0, 0): R.one}
    for c in range(1, r + 1):
        for a in range(c + 1):
            G[c, a] = G.get((c-1, a), R.zero) + q**(c-a)*G.get((c-1, a-1), R.zero)

    # A[c,d] sums signed internal flag weights ending at ONE flat of type (c,d).
    A = {(0, 0): [R.one]}
    for s in range(1, r):
        for c in range(s + 1):
            d = s-c
            p = [R.zero for _ in range(s+1)]
            for a in range(c+1):
                for b in range(d+1):
                    gap = s-a-b
                    if not gap:
                        continue
                    m = -G[c, a]*comb(d, b)
                    for i, h in enumerate(A[a, b]):
                        w = m*h
                        for j in range(gap+1):
                            p[i+j] += w
            A[c, d] = p

    # Clear all denominators in binom(n,d) by a single common factor L.
    L = factorial(r-1)
    falling = [R.one]
    for j in range(r-1):
        falling.append(falling[-1]*(n-j))
    H = [R.zero for _ in range(r)]
    for (a, b), p in A.items():
        m = (-1)**(r+1)*G[r, a]*falling[b]*(L//factorial(b))
        for i, h in enumerate(p):
            w = m*h
            for j in range(r-a-b):
                H[i+j] += w
    assert H == H[::-1]
    g = []
    rem = H[:]
    for i in range((r-1)//2+1):
        g.append(rem[i])
        for j in range(r-2*i):
            rem[i+j] -= g[-1]*comb(r-1-2*i, j)
    assert not any(rem)
    return L, g

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b-4*a*c
    a, b, c, d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def at(p, Q, N):
    return int(sum(v*(Q-2)**i*N**j for (i,j), v in p.items()))

def n_shift(p, B):
    out = defaultdict(int)
    for (i,j), v in p.items():
        for k in range(j+1):
            out[i,k] += int(v)*comb(j,k)*B**(j-k)
    return out

def lower_slice_positive(p, N):
    co = defaultdict(int)
    for (i,j), v in p.items():
        co[i] += int(v)*N**j
    return co[0] > 0 and min(co.values()) >= 0

def fixed_q(p, Q):
    co = defaultdict(int)
    for (i,j), v in p.items():
        co[j] += int(v)*(Q-2)**i
    return Poly.from_dict({(j,):v for j,v in co.items()}, z, domain=ZZ)

for r in (6, 7):
    L, g = gamma_family(r)
    D = disc(g)
    print("rank", r, "discriminant degrees (q,n)",
          tuple(max(m[i] for m in D) for i in (0,1)), flush=True)
    for Q,N in [(2,0), (3,27)]:
        assert all(at(h,Q,N) % L == 0 for h in g)
        v = [at(h,Q,N)//L for h in g]
        print("sample (q,n), gamma ascending, disc:", (Q,N), v, disc(v))

    proven = False
    for B in (0, r-1, 16, 64):
        co = n_shift(D, B)
        negatives = sum(v < 0 for v in co.values())
        small_bad = [N for N in range(B) if not lower_slice_positive(D, N)]
        print("in (q-2,n-B): B, negative coefficients, uncertified lower slices:",
              B, negatives, small_bad, flush=True)
        if not negatives and co[0,0] > 0 and not small_bad:
            print("STRICTLY POSITIVE for every real q>=2 and integer n>=0;",
                  "nonzero shifted coefficients =", sum(v != 0 for v in co.values()),
                  "unscaled shifted constant =", at(D,2,B)//L**(2 if r==6 else 4))
            proven = True
            break
    if proven:
        continue

    qs = sorted({Q for Q in range(2,129) if len(factorint(Q)) == 1}
                | {2**k for k in (8,10,12,16,24,32)})
    hit = False
    roots_seen = []
    for Q in qs:
        p = fixed_q(D, Q)
        if p.TC() > 0 and min(p.all_coeffs()) >= 0:
            continue
        boxes = p.intervals(inf=0, eps=Rational(1,8))
        if boxes:
            roots_seen.append((Q, boxes))
        ns = {0, 1}
        for (lo,hi), mult in boxes:
            for endpoint in (lo, hi):
                base = int(endpoint)
                ns.update(range(max(0,base-1),base+3))
        for N in sorted(ns):
            if p.eval(N) < 0:
                v = [at(h,Q,N)//L for h in g]
                assert p.eval(N) == disc(v)*L**(2 if r==6 else 4)
                print("COUNTEREXAMPLE (r,q,n):", (r,Q,N),
                      "gamma ascending:", v, "discriminant:", disc(v),
                      "nonnegative-axis isolators:", boxes, flush=True)
                hit = True
                break
        if hit:
            break
    if not hit:
        print("No negative discriminant at any integer n>=0 for q in", qs)
        print("q with nonnegative-axis discriminant roots:", len(roots_seen),
              "first examples:", roots_seen[:2], flush=True)
```
