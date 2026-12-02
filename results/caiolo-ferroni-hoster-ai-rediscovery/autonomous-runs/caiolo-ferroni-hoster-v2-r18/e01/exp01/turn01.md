```python
from itertools import product
from functools import cache
from fractions import Fraction
from math import comb, prod
import sympy as sp

f = [(0, 3, 5, 7, 7)[j.bit_count()] + (j == 0b1100) for j in range(16)]
assert all(f[i] + f[j] >= f[i | j] + f[i & j] for i, j in product(range(16), repeat=2))
assert all(f[i] <= f[i | j] for i, j in product(range(16), repeat=2))

# A count >= 3 has the rank effect of a full block: adding that block to
# the minimizing J costs at most 3. Thus 3 encodes "full" in a flat.
@cache
def rank(s):
    return min(f[j] + sum(s[k] for k in range(4) if not (j >> k & 1))
               for j in range(16))

flats = sorted((s for s in product(range(4), repeat=4)
                if all(rank(s[:k] + (s[k]+1,) + s[k+1:]) > rank(s)
                       for k in range(4) if s[k] < 3)),
               key=lambda s: (rank(s), s))
edges = [[(j, rank(t)-rank(s), tuple(zip(s, t)))
          for j, t in enumerate(flats) if s != t and all(a <= b for a,b in zip(s,t))]
         for s in flats]
print("flat types by rank:", [sum(rank(s) == i for s in flats) for i in range(8)])

@cache
def gamma(n, m):
    sizes = (n, n, m, m)
    h = {}
    for i in reversed(range(len(flats))):
        D = 7-rank(flats[i])
        p = [0]*D + [(-1)**D]  # B_{s,top}
        for j, d, pairs in edges[i]:
            z = prod(comb(N-a, b-a) for N,(a,b) in zip(sizes,pairs) if b != 3)
            w = -(-1)**d * z
            for k, v in enumerate(h[j]):
                if v:
                    for l in range(d+1):
                        p[k+l] += w*v
        h[i] = p
    p = h[0]
    g = []
    for k in range(4):
        g.append(p[k] - sum(g[i]*comb(6-2*i,k-i) for i in range(k)))
    assert p == [sum(g[i]*comb(6-2*i,k-i) for i in range(4)
                     if 0 <= k-i <= 6-2*i) for k in range(8)]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

for n,m in [(4,4),(4,16),(16,4),(16,16),(4,1000),(1000,4)]:
    g = gamma(n,m)
    print("n,m =",n,m,"G ascending =",g,"discriminant =",disc(g))

# Along each chain, nonfull count increments telescope to at most 2
# per block. Jumps to full have multiplicity 1 in that coordinate.
# Thus every gamma coefficient has separate degrees <= (4,4) in (n,m);
# a 5x5 grid determines it identically, not just on the sampled grid.
def differences(i,j,k):
    return sum((-1)**(i-a+j-b)*comb(i,a)*comb(j,b)*gamma(4+a,4+b)[k]
               for a in range(i+1) for b in range(j+1))

C = {(i,j): tuple(differences(i,j,k) for k in range(4))
     for i,j in product(range(5),repeat=2)}
for n,m in [(9,11),(16,4),(4,16),(16,16)]:
    assert gamma(n,m) == tuple(sum(comb(n-4,i)*comb(m-4,j)*v[k]
                                  for (i,j),v in C.items()) for k in range(4))

u,v = sp.symbols("u v")
P = lambda expr: sp.Poly(expr,u,v,domain=sp.QQ)
U = [P(prod(u-j for j in range(i))/sp.factorial(i)) for i in range(5)]
V = [P(prod(v-j for j in range(i))/sp.factorial(i)) for i in range(5)]
G = [sum((C[i,j][k]*U[i]*V[j] for i,j in C),P(0)) for k in range(4)]
D = disc(G)
assert D.eval({u:0,v:0}) == disc(gamma(4,4))
cs = D.coeffs()
print("discriminant in u=n-4,v=m-4: bidegree",D.degree_list(),
      "nonzero coefficients",len(cs),"negative",sum(1 for c in cs if c<0),
      "minimum nonzero coefficient",min(cs),"constant",D.coeff_monomial(1))
print("gamma coefficient minima (nonzero shifted monomials):",
      [min(p.coeffs()) for p in G])

# Look for a shorter certificate: fixed rational separating points for
# all cubics, via signs of their binomial-basis coefficients.
active = {ij:g for ij,g in C.items() if any(g)}
print("active binomial indices:",sorted(active))
qs = sorted({Fraction(-p,q) for p in range(1,65) for q in range(1,65)},
            key=lambda t:(abs(t.numerator)+t.denominator,t.denominator))
good = {1:[], -1:[]}
for t in qs:
    p,q = t.numerator,t.denominator
    vals = [sum(g[k]*p**k*q**(3-k) for k in range(4)) for g in active.values()]
    if min(vals)>0: good[1].append((t,min(vals),max(vals)))
    if max(vals)<0: good[-1].append((t,min(vals),max(vals)))
pair = next(((a,b) for a in good[1] for b in good[-1] if a[0]<b[0]),None)
print("fixed separators (+ then -), with min/max of q^3 times active Newton coefficients:",pair)

if any(c<0 for c in cs) and pair is None:
    for m in [4,5,6,8,12,24,100]:
        S = sp.Poly(D.as_expr().subs(v,m-4),u)
        print("m =",m,"discriminant roots for n>=4:",
              S.intervals(inf=0,eps=sp.Rational(1,10)))
```
