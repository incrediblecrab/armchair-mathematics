```python
from functools import cache
from math import factorial
import sympy as s

n, t, u = s.symbols("n t u")
h3, h4, h5 = hs = s.symbols("h3 h4 h5")
h = dict(zip((3, 4, 5), hs))

def choose(v, k):
    return s.prod(v-i for i in range(k))/s.Integer(factorial(k)) if k >= 0 else s.Integer(0)

# In a rank-5 matroid with paving dual every 6-set spans. Consequently
# a rank-k proper flat has at most k+1 points. A non-Boolean one is
# U_{j-1,j} plus k+1-j coloops, with a unique circuit of size j.
@cache
def local_flags(k, j, ranks):
    m = k + int(j != 0)
    circuit = (1 << j)-1
    def rk(F):
        return F.bit_count() - int(j != 0 and F & circuit == circuit)
    paths = {0: 1}
    for r in ranks:
        nxt = {}
        for F in range(1 << m):
            if rk(F) == r and all(rk(F | (1 << i)) > r
                                  for i in range(m) if not (F >> i) & 1):
                nxt[F] = sum(v for S,v in paths.items() if S & F == S)
        paths = nxt
    return sum(paths.values())

alpha = {0: s.Integer(1)}
for k in range(1, 5):
    exceptional = {j: h[j]*choose(n-j, k+1-j) for j in h if j <= k+1}
    # Count independent k-sets, then remove the j bases of each exceptional flat.
    ordinary = (choose(n,k) - sum(h[j]*choose(n-j,k-j) for j in h)
                - sum(j*v for j,v in exceptional.items()))
    for low in range(1 << (k-1)):
        ranks = tuple(i+1 for i in range(k-1) if low >> i & 1)
        alpha[low | (1 << (k-1))] = (
            ordinary*local_flags(k, 0, ranks)
            + sum(v*local_flags(k, j, ranks) for j,v in exceptional.items()))

def beta(T):
    return sum((-1)**((T^S).bit_count()) * alpha[S]
               for S in range(16) if S & T == S)

# Theorem 4.9: omitted stable sets are {}, {1}, {2}, {3}, {1,3}.
G = tuple(map(s.expand, (beta(15), beta(14)+beta(13)+beta(11), beta(10))))
A, B, C = G
cut = s.expand(A-B+C)
expected_cut = (-5*choose(n,4)+3*choose(n,3)-3*n+5
                +(6*choose(n-3,2)-1)*h3+(7*(n-4)-2)*h4+5*h5)
assert s.expand(cut-expected_cut) == 0
for label, v in zip("ABC", G):
    print(label, "uniform:", s.factor(v.subs(dict.fromkeys(hs, 0))),
          "circuit corrections:", [s.factor(v.coeff(q)) for q in hs])
print("general cut uniform and corrections:",
      [s.factor(cut.subs(dict.fromkeys(hs,0)))] + [s.factor(cut.coeff(q)) for q in hs])
print("n=5 free cut:", cut.subs({n:5, h3:0,h4:0,h5:0}))
print("n=6 cuts for unique circuit sizes 3,4,5,6:",
      [cut.subs({n:6, **{q:int(j==i) for i,q in h.items()}}) for j in (3,4,5,6)])

g = (n-1)*(n-4)*((n-9)*(n-16)+12)/120
A, B, C = [s.factor(v.subs({h3:0,h4:n*(n-1)/12,h5:t})) for v in G]
print("AG family Gamma(t=0):", [s.factor(v.subs(t,0)) for v in (A,B,C)])
print("AG prefix increments:", [s.diff(v,t) for v in (A,B,C)])
assert tuple(v.subs({n:16,t:0}) for v in (A,B,C)) == (1125,13189,6241)
assert tuple(v.subs({n:16,t:18}) for v in (A,B,C)) == (1107,12793,5953)
for k in (0, g.subs(n,64)):
    vals = [v.subs({n:64,t:k}) for v in (A,B,C)]
    a,b,c = vals
    print("n=64 t", k, "Gamma", vals, "cut", a-b+c, "D", b*b-4*a*c)

# Integer coefficient certificates on n=16+u, u>=0. A,C decrease, and
# Gamma(-1) increases, in t. Test the worst endpoint for each.
def shifted(label, v):
    p = s.Poly(s.cancel(v).subs(n,16+u), u)
    den, prim = p.clear_denoms(convert=True)
    coeff = list(reversed(prim.all_coeffs()))
    print(label, "den", den, "ascending integer coefficients", coeff)
    return coeff[0] > 0 and min(coeff) >= 0

assert shifted("A(g)", A.subs(t,g))
assert shifted("C(g)", C.subs(t,g))
assert shifted("-Gamma_g(-1)", (-A+B-C).subs(t,g))

D = s.expand(B**2-4*A*C)
assert s.diff(D,t,2) == 840
assert shifted("-D'(g)", -s.diff(D,t).subs(t,g))
# R' has the sign of B*(B*(C+16*A)-44*A*C); the second factor is affine.
Rsign = s.expand(B*(C+16*A)-44*A*C)
assert s.degree(Rsign,t) <= 1
print("R increasing endpoint certificates:",
      [shifted("R' sign at "+label, Rsign.subs(t,k)) for label,k in (("0",0),("g",g))])
p = s.symbols("p")
limit = [s.factor(s.limit(v.subs(t,p*choose(n,4))/choose(n,4), n,s.oo))
         for v in (A,B,C)]
a,b,c = limit
print("limiting Gamma/L", limit, "D/L^2", s.expand(b*b-4*a*c),
      "R endpoints", [s.cancel((b*b/(4*a*c)).subs(p,q)) for q in (0,s.Rational(1,5))])
```
