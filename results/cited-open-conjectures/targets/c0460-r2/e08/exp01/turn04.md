```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import isqrt
import networkx as nx
import sympy as s

# Check polynomial identities by expansion, not structural equality.
t = s.symbols("t")
assert s.expand(4 - 27*t*(1-t)**2 - (4-3*t)*(3*t-1)**2) == 0

# Stronger, uniform certificate. For 3 <= p <= q and t=sqrt(p/q),
# defect / charge = q*t*(1-t)^2/(1+t^2), where
# charge = (1/p+1/q)/sqrt(p*q). Six times the ratio is <= q-p:
sos = t**3 + ((14*t-5)**2+3)/28
assert s.expand((1-t*t)*(1+t*t)-6*t*(1-t)**2-(1-t)*sos) == 0
pairs = 0
for q in range(3,513):
    for p in range(3,q+1):
        gap = ((q-p)*(p+q)+12*p*q)**2 - 36*p*q*(p+q)**2
        assert gap >= 0 and ((gap == 0) == (p == q))
        pairs += 1
print("Universal SOS verified; independent squared-integer checks:", pairs)

# Constants in the degree-two deletion step and the one-long-tail bound.
assert 2*(s.sqrt(2)-1) < 1
assert s.sqrt(3)+s.sqrt(s.Rational(3,2))-2 < 1
assert s.Rational(1,2)+7*(s.sqrt(2)-1)/6 < 1
assert 1/(2*s.sqrt(6)) < s.Rational(1,4)

# Independent end-to-end check on reduced cores. Use exact radical sums
# and directed integer bounds for signs, including exact cancellation.
@cache
def wt(p):
    a = max(j for j in range(1,isqrt(p)+1) if p%(j*j)==0)
    q = p//(a*a)
    return q,Q(1,a*q)

def R(G,edges=None):
    v = Counter()
    for i,j in (G.edges if edges is None else edges):
        q,a = wt(G.degree[i]*G.degree[j])
        v[q] += a
    return v

def diff(A,B):
    C = A.copy()
    C.subtract(B)
    return C

def sign(C):
    C = [(q,a) for q,a in C.items() if a]
    if not C:
        return 0
    T = 10**6
    while True:
        lo = hi = 0
        for q,a in C:
            l = isqrt(q*T*T)
            u = l + (l*l != q*T*T)
            lo += a*(l if a>0 else u)
            hi += a*(u if a>0 else l)
        if lo>0 or hi<0:
            return 1 if lo>0 else -1
        T *= T

counts = Counter()
witness = None
for C in nx.graph_atlas_g():
    h = len(C)
    if not 3<=h<=5 or not nx.is_connected(C) or list(nx.bridges(C)):
        continue
    g = max(dict(C.degree()).values())
    for marks in product((0,1), repeat=h):
        if any(C.degree[i]+marks[i]<3 for i in C):
            continue
        marked = [i for i in C if marks[i]]
        P = C.copy()
        for i in marked:
            P.add_edge(i,h+i)
        RP = R(P)
        for long in [None]+marked:
            G = P.copy()
            if long is not None:
                G.add_edge(h+long,2*h+long)
            RG = R(G)
            r = nx.radius(G)
            D = max(dict(G.degree()).values())
            extra = int(long is not None)
            assert 2*(r-1) <= h-g+min(len(marked),2)+extra
            assert sign(diff(diff(RG,RP),Counter({1:Q(extra,2)}))) >= 0
            counts["reduced marked cores"] += 1
            for i,j in C.edges:
                J = G.copy()
                J.remove_edge(i,j)
                if sign(diff(R(J),RG)) <= 0:
                    break
            else:
                counts["all individual core deletions increase R"] += 1
                J = G.copy()
                J.remove_nodes_from(h+i for i in marked if i!=long)
                assert r<=nx.radius(J)+1
                saved = diff(RG,R(J))
                if sign(diff(saved,Counter({1:1}))) >= 0:
                    continue
                counts["also pass simultaneous short-tail deletion"] += 1
                charge,defect = Counter(),Counter()
                for i,j in C.edges:
                    p,q = G.degree[i],G.degree[j]
                    z,a = wt(p*q)
                    charge[z] += a*(Q(1,p)+Q(1,q))
                    defect[1] += Q(1,p)+Q(1,q)
                    defect[z] -= 2*a
                assert sign(diff(charge,Counter({1:6}))) < 0
                assert sign(diff(defect,Counter({1:D-3}))) <= 0
                assert sign(diff(RG,Counter({1:r-1}))) >= 0
                if witness is None:
                    witness = (sorted(G.edges()),r,dict(RG),dict(saved),dict(charge))
print(dict(counts))
print("First graph reaching the final bound (edges, radius, R, short-tail saving, charge):",witness)
```
