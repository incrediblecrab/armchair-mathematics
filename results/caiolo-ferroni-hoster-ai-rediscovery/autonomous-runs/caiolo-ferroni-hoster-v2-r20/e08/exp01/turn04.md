```python
import sympy as sp
from functools import cache
from itertools import combinations

q, a, e, t = sp.symbols("q a e t")
Q = q*q+q+1
# Delete a points from a fixed PG(2,q); e of its lines become empty,
# t become singletons. Initially assume its retained points still span it.
n, lines, incid = Q-a, Q-e-t, (Q-a)*(q+1)-t

@cache
def g(m,k):
    if k<0 or k>m: return 0
    if k==0 or k==m: return 1
    return sp.expand(g(m-1,k-1)+q**k*g(m-1,k))

def inside(S):
    if 4 in S: return 0
    p,l = 1 in S, 2 in S
    return incid if p and l else n if p else lines if l else 1

@cache
def alpha(S):
    total = 0
    for j in range(len(S)+1):
        if j and S[j-1]>3: break
        v = S[j-1] if j else 0
        count = inside(S[:j])
        if j<len(S):
            k = S[j]
            count *= g(5-v,k-v)-g(3-v,k-v)
            for u,w in zip(S[j:],S[j+1:]):
                count *= g(5-u,w-u)
        total += count
    return sp.expand(total)

subsets = [s for k in range(5) for s in combinations(range(1,5),k)]
def W(S):
    # Expand each Mobius interval in strict chains. A refinement with
    # internal ranks R has sign (-1)^(5+1+|R|).
    return sp.expand(sum((-1)**len(R)*alpha(R) for R in subsets if set(S)<=set(R)))

A,U,V,T,J = [W(S) for S in ((),(1,),(2,),(3,),(1,3))]
def f0(f): return f.subs({a:0,e:0,t:0})
print("Spanning plane restriction: constant, slopes in a,e,t")
for f in (A,U,V,T,J):
    print([sp.factor(w) for w in (f0(f),f.diff(a),f.diff(e),f.diff(t))])
assert [int(f.subs({q:2,a:4,e:1,t:3})) for f in (A,U,V,T,J)] == [776,1704,2008,1934,3738]
den, num = q*q*Q, q**4+q**3+q*q+q+1
rel = sp.Poly(sp.expand(den*U*T-num*A*J),a,e,t)
assert rel.coeff_monomial(1)==0
print("Difference relative to the FULL PG ratio: monomial, coefficient")
for k,v in rel.terms():
    print(k,sp.factor(v))
gap = sp.Poly(sp.expand(U*T-A*J),a,e,t)
print("Absolute gap: monomial, coefficient")
for k,v in gap.terms():
    print(k,sp.factor(v))

# Exact q=3 enumeration, comparing each new deletion to its parent, with
# both configurations still spanning the distinguished plane.
from itertools import product
from fractions import Fraction
pts = [p for p in product(range(3),repeat=3) if next((v for v in p if v),0)==1]
lm = [sum(1<<j for j,p in enumerate(pts) if sum(i*h for i,h in zip(p,l))%3==0)
      for l in pts]
coeff = [[int(v.subs(q,3)) for v in (f0(f),f.diff(a),f.diff(e),f.diff(t))]
         for f in (A,U,T,J)]
rat = {}
mins = {}
for mask in range(1<<13):
    if any((l&mask)==mask for l in lm): continue
    h = [(l&mask).bit_count() for l in lm]
    params = (1,13-mask.bit_count(),h.count(0),h.count(1))
    aa,uu,tt,jj = (sum(x*y for x,y in zip(c,params)) for c in coeff)
    v = rat[mask] = Fraction(uu*tt,aa*jj)
    k = mask.bit_count()
    if k not in mins or mins[k][0]>v: mins[k]=(v,params[1:])
better = equal = worse = 0
for m,v in rat.items():
    for k in range(13):
        b = 1<<k
        if not m&b and m|b in rat:
            parent = rat[m|b]
            better += v<parent
            equal += v==parent
            worse += v>parent
print("q=3 spanning plane subsets:",len(rat),"; deletions lowering, tying, raising ratio:",
      better,equal,worse)
print("Number retained: minimum, (deleted points, empty lines, singleton lines)")
for k in sorted(mins): print(k,*mins[k])
```
