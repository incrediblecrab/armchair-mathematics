```python
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter
import networkx as nx
import sympy as sp

# Certify the heavy-count cap using just the six-cliques: any larger
# family of heavy hyperplanes would contain one of these.
E = 255
def primal(s):
    if s.bit_count() != 3:
        return min(3, s.bit_count())
    return 3 if s & 128 or reduce(xor, (i+1 for i in range(7) if s >> i & 1)) else 2
rk = [s.bit_count()-3+primal(E ^ s) for s in range(256)]
fl = [[s for s in range(256) if rk[s] == j and all(
    rk[s | (1 << i)] > j for i in range(8) if not s >> i & 1)] for j in range(6)]
G = nx.Graph()
G.add_nodes_from(fl[4])
G.add_edges_from((h,t) for h,t in combinations(fl[4],2) if rk[h&t] == 3)
hist = Counter()
for S in nx.enumerate_all_cliques(G):
    if len(S) < 6: continue
    if len(S) > 6: break
    triple = any(sum(r & h == r for h in S) >= 3 for r in fl[3])
    packing = False
    for A in sum(fl[:3], []):
        q = [h for h in S if A & h == A]
        load = max(sum(h >> i & 1 for h in q) for i in range(8) if not A >> i & 1)
        if q and len(q) >= 2*load:
            packing = True
            break
    hist[triple,packing] += 1
assert hist[False,False] == 0
print("six-cliques by (triple through R, interval packing obstruction):", sorted(hist.items()))

g,d,x,y = sp.symbols("g d x y")
def s(b): return b*(b-1)*(b-2)*(b-3)
def m(b): return b**3*(b-2)  # polynomial branch at b>=2
def ratio(b): return (b-1)*(b-3)/b**2  # 24*C(b,4)/m(b) at b>=3
def positive_shift(P, shifts, variables):
    p = sp.Poly(P.subs(shifts), *variables)
    assert all(c >= 0 for c in p.coeffs())
    return p.as_expr()

# d=3: h=g+3 is unique. At most four others have b=g+2 since
# these, together with T, all have b>a/2. All remaining b<=g+1.
h=g+3
a=2*g+3
P3=sp.factor((g+1)**2*(s(a-1)-s(h)-4*s(g+2))
             -(m(a)-m(h)-4*m(g+2))*g*(g-2))
print("d=3 corrected margin numerator:",P3)
print("at g=2+x:", positive_shift(P3,{g:x+2},[x]))

# d>=4: one maximum; every other b<=g+2. Display the exact positive
# coefficient certificate, divided by the common positive 2*(g-1).
h=g+d
a=2*g+d
P4=sp.cancel(((g+2)**2*(s(a-1)-s(h))
              -(m(a)-m(h))*(g-1)*(g+1))/(2*(g-1)))
shift=positive_shift(P4,{g:x+2,d:y+4},[x,y])
print("d>=4 shifted certificate, coefficients by power of d-4:",
      list(reversed(sp.Poly(shift,y).all_coeffs())))

# Independent arithmetic check for all bounded cases against the explicit
# formulas, including the g=2, d=2 boundary where the margin may vanish.
from fractions import Fraction
from math import comb
def M(b): return b**3*max(0,b-2)
def R(b): return Fraction(s(b),M(b)) if b>=3 else Fraction(0)
assert all(3*(a//2+1-2)>a-2 for a in range(6,101))
for a in range(6,101):
    margins=[]
    for h in range(4,a):
        g0=a-h
        d0=h-g0
        if g0==1:
            upper=s(h)
        elif d0<=0:
            upper=M(a)*R(h)
        elif d0 in (1,2):
            upper=5*s(h)+(M(a)-5*M(h))*R(h-1)
        elif d0==3:
            upper=s(h)+4*s(h-1)+(M(a)-M(h)-4*M(h-1))*R(h-2)
        else:
            upper=s(h)+(M(a)-M(h))*R(g0+2)
        margin=(s(a-1)-upper)/Fraction(24)
        assert margin>=0, (a,h,margin)
        if g0>=2:
            margins.append((margin,h))
    if a<=10:
        print("a",a,"smallest certified Q lower bound with 4<=h<=a-2, and h:",
              min(margins) if margins else None)

# A single hyperplane height h has c=0. h=a is nef but not big;
# h=a-1 supplies a big nef equality control. For arbitrary nef D
# with h=a the effective difference a(alpha-x_T)-D bounds D^4 above
# by (a(alpha-x_T))^4=0 via flag expansion of mixed intersections.
for a in range(6,11):
    print("a",a,"single-center (V,Q) at h=a and h=a-1:",
          [(a**4-h**4,comb(a-1,4)-comb(h,4)) for h in (a,a-1)])
```
