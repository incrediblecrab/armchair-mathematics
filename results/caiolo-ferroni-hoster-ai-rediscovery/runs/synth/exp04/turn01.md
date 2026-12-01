```python
from collections import Counter
from functools import cache
from math import comb, factorial
from fractions import Fraction
import sympy as sp

q = 61
ambient = (6, 6, -1)  # dimension, quadratic rank, determinant character
assert pow(2, 30, q) == q-1 and pow(q-1, 30, q) == 1
squares = {a*a % q for a in range(1, q)}

def lines(d):
    return (q**d-1)//(q-1)

@cache
def points(T):
    d,k,e = T
    assert 0 <= k <= d and (k or e == 1)
    dist = [1]+[0]*(q-1)
    for i in range(k):
        a = 2 if i == 0 and e == -1 else 1
        new = [0]*q
        for b,c in enumerate(dist):
            for x in range(q):
                new[(b+a*x*x) % q] += c
        dist = new
    mult = q**(d-k)
    return ((dist[0]*mult-1)//(q-1),
            sum(dist[b] for b in squares)*mult//(q-1))

@cache
def good(T):
    d,k,e = T
    if not d:
        return True
    # More points than fit in a hyperplane certifies spanning.
    if sum(points(T)) > lines(d-1):
        return True
    assert (k,e) == (1,-1)  # retained points are exactly the radical
    return False

@cache
def hyper(T):
    d,k,e = T
    out = Counter()
    if d > k:
        out[d-1,k,e] += q**k * lines(d-k)
    if k:
        z,a = points((k,k,e))
        for c,h in ((1,a),(-1,lines(k)-z-a)):
            if h:
                out[d-1,k-1,e*c] += h
        if z:
            # Remove a hyperbolic plane; -1 is a square in F_61.
            out[d-1,k-2,e] += z
    assert sum(out.values()) == lines(d)
    return out

@cache
def sub(T):
    d = T[0]
    out = Counter()
    for H,h in hyper(T).items():
        for V,vh in sub(H).items():
            out[V] += h*vh
    for V,v in out.copy().items():
        f = lines(d-V[0])
        assert v % f == 0
        out[V] = v//f
    out[T] = 1
    for i in range(d):
        assert (sum(c for V,c in out.items() if V[0] == i)*lines(d-i)
                == sum(c for V,c in out.items() if V[0] == i+1)*lines(i+1))
    return out

# Propositions 4.6-4.7. Each record describes proper subflats:
# (rank, multiplicity, augmented dual Chow polynomial of the lower interval).
def recur(r, records):
    if r == 0:
        return (1,), (1,)
    h,tail = [0]*r,[0]*(r+1)
    for j,c,p in records:
        g = r-j
        assert g > 0 and len(p) == j+1
        c *= (-1)**(g+1)
        for i,b in enumerate(p):
            t = b*c
            tail[i+g] += t
            for l in range(i,i+g):
                h[l] += t
    f = [a+b for a,b in zip(h+[0],tail)]
    assert h == h[::-1] and f == f[::-1]
    return tuple(f),tuple(h)

@cache
def old(T,s):
    # Core restriction in T, direct sum with s coloops.
    r = T[0]+s
    return recur(r, ((V[0]+i, nv*comb(s,i), old(V,i)[0])
                     for V,nv in sub(T).items() if good(V)
                     for i in range(s+1) if V[0]+i < r))

def gamma(h):
    A = h[0]
    B = h[1]-5*A
    C = h[2]-10*A-3*B
    assert min(A,B,C) > 0
    return A,B,C

def ratio(g):
    a,b,c = g
    return Fraction(4*a*c,b*b)

def compute(m,n):
    @cache
    def w(T):
        z,a = points(T)
        return m*z+n*a

    @cache
    def label(K,s):
        # At fixed projected span K, count unordered independent labels
        # and old traces U, grouped by the type of U.
        if not s:
            return {K:1} if good(K) else {}
        out = Counter()
        for H,h in hyper(K).items():
            diff = w(K)-w(H)
            if diff:
                for U,b in label(H,s-1).items():
                    out[U] += h*diff*b
        assert all(v % s == 0 for v in out.values())
        return {U:v//s for U,v in out.items()}

    @cache
    def untipped(K):
        d = K[0]
        acc = [0]*(d+1)
        for s in range(d+1):
            for U,b in label(K,s).items():
                for j,a in enumerate(old(U,s)[0]):
                    acc[j] += b*a
        return tuple(acc)

    @cache
    def lifted(T,r):
        records = []
        for K,b in sub(T).items():
            d = K[0]
            if d < r:
                records.append((d,b,untipped(K)))
            if 0 < d and d+1 < r and good(K):
                records.append((d+1,b,lifted(K,d+1)[0]))
        return recur(r,records)

    ans = gamma(lifted(ambient,6)[1])
    for f in (lifted,untipped,label,w):
        f.cache_clear()
    return ans

core = gamma(old(ambient,0)[1])
print("core singular and square points:",points(ambient))
print("core gamma:",core,"ratio:",float(ratio(core)))

# u=m-1, v=n-1. Untipped counts with s labels have degree s;
# tipped subflat multiplicities do not depend on m,n. Hence total degree <=5.
u,v = sp.symbols("u v")
samples = {(i,j):compute(i+1,j+1) for i in range(6) for j in range(6-i)}
def binpoly(t,k):
    return sp.prod(t-a for a in range(k))/factorial(k)
def interpolate(component):
    expr = 0
    for i,j in samples:
        diff = sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*samples[a,b][component]
                   for a in range(i+1) for b in range(j+1))
        expr += diff*binpoly(u,i)*binpoly(v,j)
    return sp.Poly(expr,u,v,domain=sp.QQ)
G = [interpolate(k) for k in range(3)]
A,B,C = G
def evaluate(m,n):
    return tuple(p.eval({u:m-1,v:n-1}) for p in G)
for m,n in [(7,11),(61,1),(1,61)]:
    assert evaluate(m,n) == compute(m,n)

num,den = 4*A*C,B**2
D = den-num
for name,expr,t in [("(s,1)",D.as_expr().subs(v,0),u),
                    ("(1,s)",D.as_expr().subs(u,0),v),
                    ("(s,s)",D.as_expr().subs(v,u),u)]:
    ray = sp.Poly(expr,t)
    print(name,"degree",ray.degree(),"D(1)",ray.eval(0),
          "isolating intervals for roots in s-1 >= 0:",ray.intervals(inf=0))
for m,n in [(1,1),(2,1),(1,2),(61,1),(1,61),(61,61)]:
    g = evaluate(m,n)
    print((m,n),"gamma" if (m,n)==(1,1) else "ratio",
          g if (m,n)==(1,1) else float(ratio(g)))
print("D total degree, #terms, minimum shifted coefficient, constant:",
      D.total_degree(),len(D.terms()),min(D.coeffs()),D.TC())
print("minimum shifted coefficients of A,B,C:",[min(p.coeffs()) for p in G])
if min(den.coeffs())>0 and set(num.monoms()) <= set(den.monoms()):
    bounds = [num.coeff_monomial(mon)/c for mon,c in den.terms()]
    print("coefficientwise ratio bounds, rounded OUTWARD in millionths:",
          sp.floor(10**6*min(bounds)),sp.ceiling(10**6*max(bounds)))
if min(D.coeffs()) <= 0:
    for m in [*range(1,31),61,610,6100]:
        for n in [*range(1,31),61,610,6100]:
            a,b,c = evaluate(m,n)
            if b*b < 4*a*c:
                print("COUNTEREXAMPLE:",m,n,(a,b,c),"D =",b*b-4*a*c)
                break
        else:
            continue
        break
    print("Newton sample data for further exact analysis:",samples)
```
