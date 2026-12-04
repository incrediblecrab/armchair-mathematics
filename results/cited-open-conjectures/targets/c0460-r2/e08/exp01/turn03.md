```python
from math import comb
from itertools import combinations
import sympy as s

# Test an all-rank certificate for the all-direct core. W_i denotes the
# sum of the core-edge weights at i; d_i=c_i+b_i; alpha_i=sqrt(d_i/(d_i-1))-1.
# Deleting every core edge IN TURN must strictly increase R in a minimal
# violation. Sum those changes. The coefficient of W_i on the negative
# side is beta_i + b_i*alpha_i, beta_i=1/2-(d_i-1)*alpha_i.
u,v = s.symbols("u v", positive=True)  # sqrt(d), sqrt(d-1), so u^2-v^2=1
alpha = 1/(v*(u+v))
beta = s.Rational(1,2)-v**2*alpha
assert s.simplify(beta-(u-v)/(2*(u+v))) == 0
# Thus beta=1/[2*(u+v)^2] > 1/(8d), and (d-1)*alpha < 1/2.

# There is at most one length-2 tail: shorten all of them simultaneously,
# saving >1/2 each while the radius falls by at most 1.
saving = 1/s.sqrt(2) - (1-1/s.sqrt(2))/s.sqrt(3)
assert (saving-s.Rational(1,2)).is_positive

# Remove just the length-1 tails simultaneously, keeping the long one.
# The radius falls by at most 1, so minimality forces the R saving <1.
# Check the deletion-sum and simultaneous-removal identities independently
# on mixed marked cores, including adjacent short marks (cross term).
import networkx as nx
def w(G,i,j):
    return 1/s.sqrt(G.degree(i)*G.degree(j))
def R(G):
    return sum(w(G,i,j) for i,j in G.edges)
def eq(x,y):
    return s.expand(x-y).simplify()==0

examples = 0
for C in (nx.complete_graph(4), nx.complete_bipartite_graph(2,3),
          nx.wheel_graph(6)):
    h = len(C)
    for lens in ([1]*(h-1)+[2], [1]+[0]*(h-2)+[2], [0]*h):
        G = C.copy()
        for i,L in enumerate(lens):
            if L: G.add_edge(i,h+i)
            if L==2: G.add_edge(h+i,2*h+i)
        d = dict(G.degree())
        a = {i:s.sqrt(s.Rational(d[i],d[i]-1))-1 for i in C}
        W = {i:sum(w(G,i,j) for j in C[i]) for i in C}
        Echanges = 0
        for i,j in C.edges:
            J=G.copy()
            J.remove_edge(i,j)
            Echanges += R(J)-R(G)
        pen = sum((s.Rational(1,2)-(d[i]-1)*a[i])*W[i] for i in C)
        tail = sum(a[i]*((d[i]-1)*w(G,i,h+i)-W[i])
                   for i in C if lens[i])
        assert eq(Echanges,tail-pen)
        S = {i for i in C if lens[i]==1}
        J=G.copy()
        J.remove_nodes_from([h+i for i in S])
        M = sum(1/s.sqrt(d[i]) for i in S)
        cross = sum(a[i]*a[j]*w(G,i,j) for i,j in C.edges if i in S and j in S)
        assert eq(R(G)-R(J),M-sum(a[i]*W[i] for i in S)-cross)
        assert nx.radius(G)<=nx.radius(J)+1
        examples+=1
print("Exact deletion-sum and short-tail identities checked on", examples, "marked cores")

# cross <= sum_short alpha_i W_i since alpha_i<1.
# The short marks therefore contribute <1/2 to 'tail' above.
# The one possible long mark contributes <=1/(2sqrt(6))<1/4.
# Consequently sum W_i/d_i < 8 sum beta_i W_i < 6.
assert (s.Rational(1,4)-1/(2*s.sqrt(6))).is_positive

# For p<=q, ratio of edge defect to its contribution to sum W_i/d_i:
# (1/sqrt(p)-1/sqrt(q))^2 / [(1/p+1/q)/sqrt(pq)]
# = q*t*(1-t)^2/(1+t^2), t=sqrt(p/q).
t=s.symbols('t', nonnegative=True)
assert s.factor(s.Rational(4,27)-t*(1-t)**2) == -(3*t-4)*(3*t-1)**2/27
# Hence six times the ratio <= (8/9)*Delta <= Delta-3 for Delta>=27.
# Below 27, compare 6*sqrt(pq)-12pq/(p+q) with Delta-3 by integer squaring.
tested=0
tight=[]
for D in range(3,27):
    for p in range(3,D+1):
        for q in range(p,D+1):
            slack=((D-3)*(p+q)+12*p*q)**2-36*p*q*(p+q)**2
            assert slack>=0, (D,p,q,slack)
            tested+=1
            if slack==0: tight.append((D,p,q))
print("Small-degree exact integer certificates:",tested,"equality:",tight)
print("Large degrees: 6*edge ratio <= 8*Delta/9 <= Delta-3 for Delta>=27")
print("Consequence: sum_core (1/sqrt(p)-1/sqrt(q))^2 <= Delta-3.")
print("But h-2R_trim equals that sum plus sum_marked(1/d-2/sqrt(d)),")
print("and the maximum-star radius bound requires h-2R_trim > Delta-3.")
```
