```python
from collections import Counter
import networkx as nx
import sympy as sp

r, Q = sp.sqrt, sp.Rational
c, u, v = r(2)-1, 2-r(2), 3-2*r(2)
g = 1 + 1/r(2) - 2/r(5)
def Lmax(d):
    return r(Q(d,5)) + g/r(d)

# Compress the all-degree certificate into a single induction with
# rational bounds. Under a putative hit, h/2+c < uL and
# F_i < i+vL-c for 1<=i<q, by the two-arm and folded-chain bounds.
assert bool(g > 3*(1/r(2)-1/r(5)))
assert all(bool(u*Lmax(d) < Q(1,2)+c) for d in range(1,9))
# For d>=9, L/sqrt(d) <= 1/sqrt(5)+g/d.
assert bool(1/r(5)+g/9 < Q(13,24))
assert bool(u*Q(13,24) < Q(1,3))
assert bool(v*Q(13,24) < Q(3,32))
assert bool(c > Q(2,5))
# Thus F_i/sqrt(d) < (i-2/5)/3+3/32 < (i-1/10)/3.
assert -Q(2,15)+Q(3,32) < -Q(1,30)
# At i=1, F_1 < 3sqrt(d)/10 <= d/10. Hence
# M_2 >= 4d-9-5F_1 > 7d/2-9 >= 5d/2.
print("Uniform certificate: d>=9, h<2sqrt(d)/3, F_i<(i-1/10)sqrt(d)/3, M_2>5d/2.")

# With M_i >= f*d the sufficient doubling test reduces to
# 2f > [(3+1/f)*(i-1/10)/3]^2, f=(5/2)*2^(i-2).
for i in (2,3):
    f = Q(5,2)*2**(i-2)
    diff = 2*f - ((3+1/f)*(i-Q(1,10))/3)**2
    assert diff > 0
    print("Squared doubling-test margin at i =",i,":",diff)
assert Q(39,29)**2 < 2  # growth of i-1/10 from i>=3
assert 5 > 2**2 and Q(4,3)**2 < 2  # terminal comparison at q>=2

# Independently audit both gluing estimates on blocks saturating Lmax.
# Path 0..q, s=0, b=q. Join s to a 4-regular circulant of order d-1;
# join b to a fresh such circulant of order d-2 and one private leaf.
# The path to that leaf realizes T=q+1. No off-path vertex peels.
def block(q,d):
    B = nx.path_graph(q+1)
    start = q+1
    for hub,n in [(0,d-1),(q,d-2)]:
        for i in range(n):
            B.add_edge(hub,start+i)
            for t in (1,2):
                B.add_edge(start+i,start+(i+t)%n)
        start += n
    B.add_edge(q,start)
    return B,start

def edge_sum(G):
    C = Counter(G.degree(x)*G.degree(y) for x,y in G.edges)
    return sum((n/r(p) for p,n in C.items()),sp.S.Zero)

def folded_four(B,q,ball):
    G = nx.Graph()
    for j in range(4):
        s,b = (j,(j+1)%4) if j%2==0 else ((j+1)%4,j)
        def label(x):
            if x==0: return ("junction",s)
            if x==q: return ("junction",b)
            if x in ball: return ("shared",b,x)
            return ("private",j,x)
        G.add_edges_from((label(x),label(y)) for x,y in B.edges)
    return G

nchecks = 0
for d,q in [(9,11),(11,17),(20,23)]:
    B,leaf = block(q,d)
    assert B.degree(0)==B.degree(q)==d
    dist = nx.single_source_shortest_path_length(B,q)
    T = max(nx.eccentricity(B,0),nx.eccentricity(B,q))
    assert T==q+1
    L = sum(1/r(d*B.degree(x)) for x in B[q])
    assert sp.simplify(L-Lmax(d))==0
    assert bool(u*L > Q(1,2)+c)  # two-arm test alone really is inconclusive

    R0 = edge_sum(folded_four(B,q,{q}))
    H = nx.Graph()
    for j in range(2):
        H.add_edges_from((((0,0) if x==0 else (j,x)),
                          ((0,0) if y==0 else (j,y))) for x,y in B.edges)
    assert nx.shortest_path_length(H,(0,leaf),(1,leaf))==2*T
    assert sp.simplify(edge_sum(H)-R0/2-u*L)==0

    for i in range(1,q):
        ball = {x for x in B if dist[x]<=i}
        G = folded_four(B,q,ball)
        assert nx.shortest_path_length(G,("junction",0),("junction",2))==2*(q-i)
        F = sum(1/r(B.degree(x)*B.degree(y)) for x,y in B.subgraph(ball).edges
                if q not in (x,y))
        assert bool(sp.simplify((R0-edge_sum(G))/2-c*L-F)>=0)
        if i==1:
            assert F==Q(2*(d-2),5) and bool(F>1+v*L-c)
        nchecks += 1
print("Direct edge sums and distances confirm all",nchecks,
      "ball folds and all three two-arm corrections on the stress blocks.")
```
