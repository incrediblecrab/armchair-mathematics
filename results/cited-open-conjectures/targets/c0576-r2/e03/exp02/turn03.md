```python
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter
import networkx as nx
import sympy as sp

# Can the asymmetric exclusion extend to all a on this same matroid?
E = 255
def primal(s):
    if s.bit_count() != 3:
        return min(3,s.bit_count())
    return 3 if s&128 or reduce(xor,(i+1 for i in range(7) if s>>i&1)) else 2
rk = [s.bit_count()-3+primal(E^s) for s in range(256)]
fl = [[s for s in range(256) if rk[s]==j and all(rk[s|1<<i]>j for i in range(8) if not s>>i&1)] for j in range(6)]
Hs,Rs=fl[4],fl[3]
graph=nx.Graph()
graph.add_nodes_from(Hs)
graph.add_edges_from((s,t) for s,t in combinations(Hs,2) if rk[s&t]==3)
cliques=list(nx.enumerate_all_cliques(graph))
def packing(S):
    for A in sum(fl[:3],[]):
        q=[h for h in S if A&h==A]
        if q and len(q)>=2*max(sum(h>>i&1 for h in q) for i in range(8) if not A>>i&1):
            return False
    return True
# For a>=8, three hyperplanes of height >a/2 through one R already
# violate sum(b_H-2)_+ <= a-2.  Other clique restrictions are a-free.
packing_ok=[s for s in cliques if packing(s)]
ok=[s for s in packing_ok if all(sum(r&h==r for h in s)<=2 for r in Rs)]
cap=max(map(len,ok))
print("heavy clique histograms (all, density<2, also triple cap):",
      *[sorted(Counter(map(len,L)).items()) for L in (cliques,packing_ok,ok)])
print("cap and attaining masks:", cap,next(s for s in ok if len(s)==cap))

x,y=sp.symbols('x y')
def s(b): return b*(b-1)*(b-2)*(b-3)  # 24 times binom(b,4)
def m(b): return b**3*(b-2)          # used only for b>=2
def cert(name,expr,*v):
    p=sp.Poly(expr,*v)
    neg=[(t,int(c)) for t,c in p.terms() if c<0]
    print(name, "constant",p.TC(),"degree",p.total_degree(),"negative terms",neg,
          "coefficients" if len(v)==1 else "nonzero terms",
          p.all_coeffs() if len(v)==1 else len(p.terms()))

# h<=a/2: 24*C(b,4)/m(b) <= (a-2)(a-6)/a^2.
a=x
print("low h margin:",sp.factor(s(a-1)-m(a)*(a-2)*(a-6)/a**2))
# Put g=a-h, d=h-g.  d=1,2: use at most cap heaviest hyperplanes,
# and the moment-to-score ratio for h-1 everywhere else.
for d in (1,2):
    g=sp.Symbol("g")
    h=g+d
    a=g+h
    P=(h-1)**2*(s(a-1)-cap*s(h))-(m(a)-cap*m(h))*(h-2)*(h-4)
    print("d =",d,"score margin numerator:",sp.factor(P))
    for start in range(2,12):
        if all(c>=0 for c in sp.Poly(P.subs(g,x+start),x).all_coeffs()):
            cert("d=%d, g >= %d"%(d,start),P.subs(g,x+start),x)
            print("remaining individual margins:",[(i,int(P.subs(g,i))) for i in range(2,start)])
            break
# d>=3: the heaviest T is unique and every other b is <=g+2.
# Subtract its moment before applying the efficiency ratio for g+2.
g,d=sp.symbols('g d')
h=g+d
a=g+h
P=(g+2)**2*(s(a-1)-s(h))-(m(a)-m(h))*(g-1)*(g+1)
print("unique maximum margin factorization:",sp.factor(P))
cert("all g>=2, d>=3",P.subs({g:x+2,d:y+3}),x,y)
for G,D in [(3,3),(4,3),(5,3),(2,4),(2,5),(5,5)]:
    if all(c>=0 for c in sp.Poly(P.subs({g:x+G,d:y+D}),x,y).coeffs()):
        print("coefficientwise certificate also holds from g,d =",G,D)
for G in range(2,7):
    cert("fixed g=%d, d>=3"%G,P.subs({g:G,d:x+3}),x)
for D in (3,4,5):
    cert("fixed d=%d, g>=2"%D,P.subs({g:x+2,d:D}),x)
```
