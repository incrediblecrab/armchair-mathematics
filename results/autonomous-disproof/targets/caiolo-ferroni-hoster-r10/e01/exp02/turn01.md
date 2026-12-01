```python
from math import comb, factorial
from functools import cache
import sympy as s
from sympy.polys.rings import ring

A, u, v = ring("u,v", s.ZZ)  # u=n-n0, v=q-2
q = v + 2
z = s.Symbol("z")

def build(g, r, n0):
    @cache
    def gaussian(a, i):
        if i == 0 or i == a:
            return A.one
        return gaussian(a-1, i-1) + q**i * gaussian(a-1, i)

    # Proposition 4.6: bottom row of the inverse incidence function F*.
    F = {(0, 0): [A.one]}
    for k in range(1, r):
        for a in range(min(g, k)+1):
            b = k-a
            p = [A.zero for _ in range(k+1)]
            for (i, j), f in F.items():
                if i > a or j > b:
                    continue
                d = k-i-j
                w = (-1)**(d+1) * gaussian(a, i) * comb(b, j)
                for h, c in enumerate(f):
                    t = w*c
                    for e in range(d+1):
                        p[h+e] += t
            F[a, b] = p

    # Combine Propositions 4.6 and 4.7 at the top. Its proper-flat
    # multiplier is (-1)^(d+1) (1+x+...+x^(d-1)), not the augmented one.
    scale = factorial(r-1)
    choose = []
    falling = A.one
    for j in range(r):
        choose.append((scale//factorial(j))*falling)
        falling *= u+n0-j
    H = [A.zero for _ in range(r)]
    for (i, j), f in F.items():
        d = r-i-j
        w = (-1)**(d+1)*gaussian(g, i)*choose[j]
        for h, c in enumerate(f):
            t = w*c
            for e in range(d):
                H[h+e] += t
    assert H == H[::-1]
    G = []
    for k in range((r-1)//2+1):
        G.append(H[k] - sum(comb(r-1-2*i, k-i)*G[i] for i in range(k)))
    assert all(H[k] == sum(comb(r-1-2*i, k-i)*c for i,c in enumerate(G)
                           if i <= k <= r-1-i) for k in range(r))
    if len(G) == 3:
        a,b,c = G
        D = b*b-4*a*c
    else:
        a,b,c,d = G
        D = b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d
    return H,G,D,scale

def value(p, U, V):
    return int(sum(c*U**i*V**j for (i,j),c in p.items()))

@cache
def newton(k):
    # Coefficients of t^k in the binomial(t,h) basis.
    if not k:
        return (1,)
    old = newton(k-1)+(0,)
    return tuple(h*(old[h]+(old[h-1] if h else 0)) for h in range(k+1))

def newton_stats(p):
    terms = {}
    for (i,j), c in p.items():
        for h,a in enumerate(newton(i)):
            if a:
                for k,b in enumerate(newton(j)):
                    if b:
                        terms[h,k] = terms.get((h,k),0)+int(c)*a*b
    neg = [ij for ij,c in terms.items() if c<0]
    return len(terms),len(neg),neg[:12],terms.get((0,0),0)

def specialize_v(p, V):
    cf = {}
    for (i,j), c in p.items():
        cf[i] = cf.get(i,0)+int(c)*V**j
    return s.Poly.from_dict({(i,):c for i,c in cf.items()}, z, domain=s.ZZ)

for g,r,n0 in [(6,6,0),(4,7,4)]:
    H,G,D,scale = build(g,r,n0)
    print("family", (g,r,n0), "scale",scale, flush=True)
    print("q=2,n=n0: H", [value(p,0,0)//scale for p in H],
          "gamma", [value(p,0,0)//scale for p in G], flush=True)
    st = newton_stats(D)
    print("scaled discriminant degrees (n,q)",tuple(max(m[i] for m in D) for i in (0,1)),
          "Newton (stored,negative,first negative indices,constant)", st, flush=True)
    if st[1] == 0 and st[3] > 0:
        print("Strictly positive discriminant for ALL integer q>=2 and n>=n0.", flush=True)
        continue
    qs = sorted({p**k for p in s.primerange(2,128) for k in range(1,8) if p**k <= 4096}
                | {2**k for k in (16,32,64)})
    with_roots = []
    for Q in qs:
        p = specialize_v(D,Q-2)
        if p.TC()>0 and all(c>=0 for c in p.all_coeffs()):
            continue
        roots = p.intervals(inf=0,eps=s.Rational(1,4))
        if roots:
            with_roots.append((Q, roots))
        test = {0} | {int(s.floor(a))+k for ((a,b),m) in roots for k in range(3)}
        bad = next((U for U in sorted(test) if U>=0 and p.eval(U)<0),None)
        if bad is not None:
            gamma = [value(t,bad,Q-2)//scale for t in G]
            print("COUNTEREXAMPLE g,r,q,n",g,r,Q,bad+n0,
                  "H", [value(t,bad,Q-2)//scale for t in H],
                  "gamma", gamma, "disc", s.discriminant(sum(c*z**i for i,c in enumerate(gamma)),z),
                  flush=True)
            break
    else:
        print("No negative discriminant at any admissible integer n for",len(qs),
              "tested field sizes; q with nonnegative-axis roots:",len(with_roots),
              "first examples:",with_roots[:3],flush=True)
```
