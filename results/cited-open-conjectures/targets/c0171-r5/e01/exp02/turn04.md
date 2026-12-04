```python
from fractions import Fraction as F
from functools import cache
from math import isqrt
from collections import Counter
import networkx as nx
import sympy as sp

Q = 10**15

@cache
def inv(d):
    k = isqrt(Q*Q//d)
    return F(k,Q), F(k + (k*k*d != Q*Q),Q)

@cache
def diff2(a,b):
    # Upper bound on (1/sqrt(a)-1/sqrt(b))^2, a <= b.
    assert a <= b
    return (inv(a)[1]-inv(b)[0])**2

@cache
def spoke_cost(tmax):
    return max(diff2(2,2+t)/t for t in range(1,tmax+1))

def bounds(h,D):
    # Chords covered by <= h hubs. On the rim, charge edge (u,v)
    # to the squares of the two deviations from 1/sqrt(2).
    # Nonhubs have degree 2+t, 0<=t<=h, and sum_nonhubs t<=h(D-2).
    # Each of the <=h(D-2) chords has both degrees in [3,D].
    B = (h*diff2(2,D)
         + h*(D-2)*spoke_cost(min(h,D-2))
         + F(h*(D-2),2)*diff2(3,D))
    # After one step from a maximum-degree vertex, n-D-1 rim
    # vertices remain. Rim steps eat each missing block from both ends.
    loss = (D+1)//2-1
    # First leaf at degree d increases R by at least
    # [1-(sqrt(d(d+1))-d)/sqrt(2)]/sqrt(d+1).
    # sqrt(d(d+1))-d < 1/2. Further leaves cannot decrease R.
    gain = (1-inv(2)[1]/2)*inv(D+1)[0]
    return loss-B, loss-B-1+gain

def floorgrid(x):
    return (x*Q).__floor__()

for h in range(2,9):
    rec = []
    first_unresolved = None
    for D in range(3,2001):
        a,b = bounds(h,D)
        if b <= 0:
            first_unresolved = D
            break
        rec.append((b,D,a))
    worst = min(rec,default=None)
    print("hub cover <=",h,"all even rim orders, with arbitrary leaf subset;",
          "first D not certified through 2000",first_unresolved,
          "worst certified leaf-gap lower bound (numerator,D,denominator)",
          (floorgrid(worst[0]),worst[1],Q) if worst else None)

# Close the unbounded degree tail for two hubs without extrapolating.
# B < 1 + (D-2)*(1/3 + 1/20) since 2*spoke_cost(2)<1/20.
# Hence even after allowing radius to rise by 1 the gap is greater
# than D/2-2 - [1+(D-2)*23/60], an increasing affine function.
assert 2*spoke_cost(2) < F(1,20)
tail = lambda D: F(D,2)-3-F(23,60)*(D-2)
assert tail(20) == F(1,10) and tail(21)>tail(20)
small = min((bounds(2,D)[1],D) for D in range(3,20))
assert small[0] > F(1,10)
print("two hubs D=3..19 worst D",small[1],
      "leaf-gap lower numerator",floorgrid(small[0]),"over",Q,
      "D>=20 exact tail at 20",tail(20),"slope",tail(21)-tail(20))

# Independent cut test for the unrestricted one-arc experiment.
# Opening a degree-2/degree-2 return edge creates two endpoints at
# distance L-1+s. Compute the exact change in R from edge counts.
def product_counts(G):
    return Counter(G.degree[u]*G.degree[v] for u,v in G.edges)

tested = 0
changes = Counter()
for A in range(2,6):
    L = 2*A + A%2
    n = A+L
    pool = [(i,j) for i in range(A+1) for j in range(i+2,A+1)]
    for mask in range(1,1<<len(pool)):
        arc = nx.path_graph(A+1)
        arc.add_edges_from(e for k,e in enumerate(pool) if mask>>k & 1)
        s = nx.shortest_path_length(arc,0,A)
        G = nx.cycle_graph(n)
        G.add_edges_from(arc.edges)
        r = nx.radius(G)
        closed = product_counts(G)
        u = A + L//2 - 1
        v = u + 1
        G.remove_edge(u,v)
        assert nx.shortest_path_length(G,u,v) == L-1+s
        assert r == (L+s)//2
        opened = product_counts(G)
        change = tuple((k,closed[k]-opened[k]) for k in sorted(closed.keys()|opened.keys())
                       if closed[k]!=opened[k])
        changes[change] += 1
        tested += 1
for change,count in changes.items():
    exact = sum(c/sp.sqrt(k) for k,c in change)
    assert (exact-(sp.Rational(3,2)-sp.sqrt(2))).is_nonnegative
    print("cut test cases",count,"exact R(closed)-R(opened)",exact)
print("cut tests total",tested,
      "Yang-Lu applied after cutting gives R(closed) >= (L+s)/2.")
```
