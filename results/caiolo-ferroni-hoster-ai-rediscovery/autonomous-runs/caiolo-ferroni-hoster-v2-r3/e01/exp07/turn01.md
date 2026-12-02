```python
from itertools import product
from math import comb, prod
import sympy as sp

caps = (2, 3, 4)
types = sorted((u for u in product(*(range(d+1) for d in caps))
                if sum(u) < 7), key=sum)
zero = (0, 0, 0)
levels = [[u for u in types if sum(u) == r] for r in range(7)]

def gamma(N):
    edges = {(u,v): prod(comb(n-i,j-i) if j < d else 1
                         for n,d,i,j in zip(N,caps,u,v))
             for u in types for v in types
             if u != v and all(i <= j for i,j in zip(u,v))}
    chains = [{zero: 1}]
    f = [1]
    for mask in range(1,64):
        r = mask.bit_length()
        prev = chains[mask ^ (1 << (r-1))]
        curr = {v: sum(count * edges.get((u,v),0) for u,count in prev.items())
                for v in levels[r]}
        chains.append(curr)
        f.append(sum(curr.values()))
    h = f[:]
    for bit in (1,2,4,8,16,32):
        for m in range(64):
            if m & bit:
                h[m] -= h[m ^ bit]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    return tuple(g)

U,V,W = X = sp.symbols("U V W")  # a-3, b-4, c-5
grid = list(product(range(2),range(3),range(4)))
data = {(i,j,k): gamma((3+i,4+j,5+k)) for i,j,k in grid}
def newton_basis(x,d):
    return prod(x-i for i in range(d))/sp.Integer(sp.factorial(d))
G = [sp.Poly(0,*X,domain=sp.QQ) for _ in range(4)]
for i,j,k in grid:
    basis = sp.Poly(prod(newton_basis(x,d) for x,d in zip(X,(i,j,k))),
                    *X,domain=sp.QQ)
    weights = [(p,(-1)**(i+j+k-sum(p))*comb(i,p[0])*comb(j,p[1])*comb(k,p[2]))
               for p in product(range(i+1),range(j+1),range(k+1))]
    for m in range(4):
        G[m] += basis * sum(w*data[p][m] for p,w in weights)

def at(P,xyz):
    return sum(c*prod(x**e for x,e in zip(xyz,idx)) for idx,c in P.terms())
assert tuple(at(P,(4,6,9)) for P in G) == gamma((7,10,14))
A,B,C,D = G
disc = B**2*C**2 - 4*A*C**3 - 4*B**3*D - 27*A**2*D**2 + 18*A*B*C*D
print("Gamma(3,4,5), ascending:", data[0,0,0])
print("disc at (3,4,5):", disc.coeff_monomial((0,0,0)))
print("disc multidegree, nonzero count, min, max, negative count:",
      disc.degree_list(),len(disc.terms()),min(disc.coeffs()),max(disc.coeffs()),
      sum(1 for c in disc.coeffs() if c < 0))
print("gamma coefficient minima on the 24-monomial box:",
      [min(P.coeff_monomial(e) for e in grid) for P in G])

# Look for parameter-independent rational separators of the three roots.
rows = [[P.coeff_monomial(e) for P in G] for e in grid]
def sign_bounds(p,q):
    vals = [sum(row[m]*(-p)**m*q**(3-m) for m in range(4)) for row in rows]
    return min(vals),max(vals),vals[0]
qs = sorted({sp.Rational(p,q) for q in range(1,65) for p in range(1,4*q+1)},
            key=lambda r:(r.q,r.p))
neg = next((r for r in qs if sign_bounds(r.p,r.q)[1] < 0),None)
pos = next((r for r in qs if neg is not None and r > neg
            and sign_bounds(r.p,r.q)[0] > 0),None)
for r in (neg,pos):
    if r is not None:
        print("t, min/max/constant monomial coefficients of denominator^3 * Gamma(t):",
              -r,sign_bounds(r.p,r.q))

# On each slice, strictly positive shifted coefficients already certify the
# entire half-line. Otherwise isolate every nonnegative root exactly.
for a,b in [(3,4),(3,50),(50,4),(50,50)]:
    coeff = [sum(c*(a-3)**i*(b-4)**j for (i,j,k),c in disc.terms() if k == n)
             for n in range(13)]
    Q = sp.Poly.from_list(coeff[::-1],W,domain=sp.QQ)
    if min(coeff) >= 0 and coeff[0] > 0:
        print("slice", (a,b), "no negative interval on c>=5; positive tail")
    else:
        print("slice", (a,b), "isolators in c-5:", Q.intervals(inf=0,eps=sp.Rational(1,100)),
              "value at c=5:", coeff[0], "tail sign:", sp.sign(Q.LC()))
```
