```python
from math import comb, factorial
from sympy import ZZ, Poly, Rational, symbols, floor, discriminant
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
z = symbols("z")

def grouped_gamma(r):
    # q = 2+u, m = v. Scale H by (r-1)! to stay in ZZ[u,v].
    q = u + 2
    G = {(0, 0): R.one}
    for n in range(1, r + 1):
        for k in range(n + 1):
            G[n, k] = G.get((n-1, k-1), R.zero) + q**k * G.get((n-1, k), R.zero)

    # Proposition 4.6: grouped inversion for the bottom row of F*.
    F = {(0, 0): [R.one]}
    for n in range(1, r):
        for i in range(n + 1):
            j = n - i
            f = [R.zero for _ in range(n + 1)]
            for a in range(i + 1):
                for b in range(j + 1):
                    d = n - a - b
                    if not d:
                        continue
                    w = (-1)**(d + 1) * G[i, a] * comb(j, b)
                    for h, val in enumerate(F[a, b]):
                        t = w * val
                        for k in range(d + 1):
                            f[h+k] += t
            F[i, j] = f

    scale = factorial(r - 1)
    choose = []
    falling = R.one
    for b in range(r):
        choose.append((scale // factorial(b)) * falling)
        falling *= v - b

    # Combine Propositions 4.6 and 4.7: the top weight is
    # (-1)^(d+1) (1+x+...+x^(d-1)), not the augmented weight.
    H = [R.zero for _ in range(r)]
    for (a, b), f in F.items():
        d = r - a - b
        w = (-1)**(d + 1) * G[r, a] * choose[b]
        for h, val in enumerate(f):
            t = w * val
            for k in range(d):
                H[h+k] += t
    assert H == H[::-1]

    gamma = []
    residual = H[:]
    for k in range((r-1)//2 + 1):
        g = residual[k]
        gamma.append(g)
        for j in range(r - 2*k):
            residual[k+j] -= g * comb(r-1-2*k, j)
    assert not any(residual)
    return scale, gamma

def disc(g):
    if len(g) == 3:
        a, b, c = g
        return b*b - 4*a*c
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def shift_m(p, s):
    out = {}
    for (i, j), c in p.items():
        for k in range(j + 1):
            key = i, k
            out[key] = out.get(key, 0) + c * comb(j, k) * s**(j-k)
    return {k:c for k,c in out.items() if c}

def at(p, q, m):
    return sum(int(c) * (q-2)**i * m**j for (i,j),c in p.items())

def actual(g, scale, q, m):
    raw = [at(p,q,m) for p in g]
    assert all(c % scale == 0 for c in raw)
    coeffs = [c//scale for c in raw]
    A = Poly.from_list(coeffs[::-1], z, domain=ZZ)
    return coeffs, A.degree(), discriminant(A.as_expr(),z)

fields = [2,3,4,5,7,8,9,11,13,16,25,32,49,64,127,256,1024,65536,2**32]
for r in (6,7):
    scale, g = grouped_gamma(r)
    D = disc(g)
    print("rank",r,"disc bidegree (q,m)",tuple(max(k[i] for k in D) for i in (0,1)))
    print("q=2,m=4: (gamma ascending, degree, discriminant)",actual(g,scale,2,4))
    universal = False
    for s in (0,1,2,4,6,12,24):
        terms = shift_m(D,s)
        neg = sum(c < 0 for c in terms.values())
        if s == 0 or neg == 0:
            print("shift m =",s,"nonzero terms",len(terms),"negative terms",neg,
                  "constant positive",terms.get((0,0),0)>0)
        if neg or terms.get((0,0),0) <= 0:
            continue
        # The quadrant m>=s is certified. Check the finitely many integer strips.
        strips = [{i:c for (i,j),c in shift_m(D,t).items() if j == 0}
                  for t in range(s)]
        if all(P.get(0,0)>0 and min(P.values())>=0 for P in strips):
            print("CERTIFIED: positive discriminant for all real q>=2 and integer m>=0;",
                  "strip term counts",[len(P) for P in strips])
            universal = True
            break
    if universal:
        continue

    for q in fields:
        co = [0]*(1+max(j for i,j in D))
        for (i,j),c in D.items():
            co[j] += int(c)*(q-2)**i
        P = Poly.from_list(co[::-1],z,domain=ZZ)
        if min(co)>=0 and co[0]>0:
            print("q",q,"positive for all real m>=0 (coefficients)")
            continue
        roots = P.intervals(inf=0,eps=Rational(1,4))
        tests = {0,1}
        for ((lo,hi),mult) in roots:
            tests.update(range(max(0,int(floor(lo))-1),int(floor(hi))+3))
        bad = [m for m in sorted(tests) if P.eval(m)<0]
        print("q",q,"nonnegative real discriminant-root intervals",roots,
              "negative integer witness",bad[:1])
        if bad:
            print("CANDIDATE (r,q,m)",(r,q,bad[0]),actual(g,scale,q,bad[0]))
            break
```
