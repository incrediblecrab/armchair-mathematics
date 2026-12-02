```python
from functools import cache
from math import comb, factorial
from sympy import Poly, ZZ, oo, symbols
from sympy.polys.rings import ring

R, u, v = ring("u,v", ZZ)
one = R.one
t = symbols("t")

@cache
def gaussian(N, k, field):
    if k == 0 or k == N:
        return one
    q = 2 + (u if field == 0 else v)
    return gaussian(N-1, k-1, field) + q**k * gaussian(N-1, k, field)

@cache
def extensions(factor, i, j):
    kind, N, field = factor
    if kind == "PG":
        return gaussian(N-i, j-i, field)
    if kind == "line":
        return 3+v if (i,j) == (0,1) else one  # m=2+v
    # n=120v. This is a polynomial parametrization, not a restriction
    # to multiples of 120: an integer n is evaluated at v=n/120.
    k = j-i
    p = one
    for a in range(k):
        p *= 120*v-i-a
    return p.exquo(R(factorial(k)))

def compute(A, B, r):
    types = sorted(((i,j) for i in range(min(r,A[1]+1))
                    for j in range(min(r-i,B[1]+1))), key=sum)
    h = {}
    for i,j in reversed(types):
        D = r-i-j
        # V[u,top]-W[u,top], with H[top,top]=1.
        p = [(-1)**(D+1)*one for _ in range(D)]
        for (k,l), hv in h.items():
            if k < i or l < j:
                continue
            d = k+l-i-j
            c = (-1)**(d+1)*extensions(A,i,k)*extensions(B,j,l)
            for a, z in enumerate(hv):
                cz = c*z
                for b in range(d+1):
                    p[a+b] += cz
        h[i,j] = p
    H = h[0,0]
    rem = H.copy()
    G = []
    for a in range((r-1)//2+1):
        z = rem[a]
        G.append(z)
        for b in range(r-2*a):
            rem[a+b] -= comb(r-1-2*a,b)*z
    assert not any(rem)
    return G

def discriminant(g):
    if len(g) == 3:
        c,b,a = g
        return b*b-4*a*c
    if len(g) == 4:
        d,c,b,a = g
        return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    e,d,c,b,a = g
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return (4*I**3-J**2).exquo(R(27))

def evaluate(p, U=0, V=0):
    return sum(int(z)*U**i*V**j for (i,j),z in p.items())

def negative_roots(g):
    P = Poly.from_list(g[::-1], t, domain=ZZ)
    S = P.sqf_part()
    return int(S.count_roots(-oo,0)), S.degree()

families = [
    ("T7(PG5+line)", ("PG",6,0), ("line",2,1), 7),
    ("PG6+line", ("PG",7,0), ("line",2,1), 9),
    ("T6(PG2+PG3)", ("PG",3,0), ("PG",4,1), 6),
    ("T6(PG5+Boolean)", ("PG",6,0), ("Bool",5,1), 6),
]

for name,A,B,r in families:
    G = compute(A,B,r)
    D = discriminant(G)
    g0 = [evaluate(z) for z in G]
    nneg, deg = negative_roots(g0)
    negterms = [((i,j),int(c)) for (i,j),c in D.items() if c<0]
    print(name, flush=True)
    print("  origin gamma (ascending):",g0,"Sturm:",(nneg,deg))
    print("  origin discriminant:",evaluate(D))
    print("  discriminant bidegree:",(D.degree(u),D.degree(v)),
          "terms:",len(D),"negative coefficients:",len(negterms))
    print("  each gamma has nonnegative coefficients and positive constant:",
          [all(c>=0 for c in z.values()) and evaluate(z)>0 for z in G])
    if name.startswith("T7"):
        k = max(z.degree(u) for z in G)
        print("  leading q degree:",k,"gamma coefficients at that degree:",
              [str(sum(int(c)*symbols('v')**j for (i,j),c in z.items() if i==k))
               for z in G])
    if not negterms and evaluate(D)>0:
        print("  discriminant strictly positive on entire shifted quadrant", flush=True)
    else:
        print("  first negative terms:",sorted(negterms)[:4], flush=True)
        for q in (2,3,4,5,7,8,9,16,31,64,127,256,1024):
            for V in (0,1,2,3,5,12,30,125,q,q*q,q**4,q**8):
                g = [evaluate(z,q-2,V) for z in G]
                nr, ds = negative_roots(g)
                if nr < ds:
                    print("  COUNTEREXAMPLE q,u,v =",q,q-2,V,"gamma =",g,
                          "discriminant =",evaluate(D,q-2,V),"Sturm =", (nr,ds),
                          flush=True)
                    break
            else:
                continue
            break
        else:
            print("  no failure on fallback grid", flush=True)
```
