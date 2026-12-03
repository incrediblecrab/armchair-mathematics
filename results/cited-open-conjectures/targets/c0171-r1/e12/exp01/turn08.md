```python
from collections import Counter
import sympy as S
import networkx as nx

Q, rt = S.Rational, S.sqrt
D, X = S.symbols("D X", positive=True)
a = Q(9,20)+Q(11,10)/D
L = (20*D-33)/9
B = (5*D-12)/2
print("undirected local scalar slack at X=0:", S.factor(L*a-D))
print("slack identity:",
      S.factor((L-B*X)*(a+X)-D-(L*a-D)-X*(L-B*(a+X))))
print("for D>=18 and X=1/M<=1/4: L-2D at 18:", (L-2*D).subs(D,18),
      "a(18):", a.subs(D,18),
      "uniform coefficient floor, as a multiple of D:",
      2-Q(5,2)*(a.subs(D,18)+Q(1,4)))

# Fold *the entire ball* B_i (including x) instead of discarding it.
# Use the cap A's own root degree k. Under failure,
# 2R(A)=2W+2s/sqrt(k)<h-2+sqrt(2)+2s0/sqrt(k).
# 2R(A)-R(fold_i) pays every UNDIRECTED internal edge once.
def wt(G, edges):
    return sum(m/rt(d) for d,m in
               Counter(G.degree[a]*G.degree[b] for a,b in edges).items())

checks = 0
for P,d in ((0,27),(1,36),(2,49)):
    j, i = 2+2*P, 4+2*P
    for extra in (1,2,5):
        h=i+extra
        H=nx.path_graph(h+1)
        U=list(range(h+1,h+d))
        V=list(range(h+d,h+2*d-2))
        H.add_edges_from(nx.complete_graph([1]+U).edges)
        H.remove_edge(1,U[-1])
        H.add_edge(0,U[0])
        H.add_edges_from(nx.complete_graph([i-1,i]+V).edges)
        lev=nx.single_source_shortest_path_length(H,0)
        ball={z for z in H if lev[z]<=i}
        inside=[(a,b) for a,b in H.edges if a in ball and b in ball]
        I=wt(H,inside)
        F=nx.Graph()
        for sheet in (0,1):
            f=lambda a: (a,0 if a in ball else sheet)
            F.add_edges_from((f(a),f(b)) for a,b in H.edges)
        assert nx.shortest_path_length(F,(h,0),(h,1))==2*(h-i)
        surplus=S.expand(2*wt(H,H.edges)-wt(F,F.edges)-I)
        assert surplus.is_nonnegative
        M=rt(max(H.degree[z] for z in ball))
        for v in (1,U[0]):
            dv=H.degree[v]
            # Charge directed u->w only for u in N(v). Even if both
            # directions are used their sum does not exceed this edge weight:
            # (1/sqrt(d_u)-1/M)*(1/sqrt(d_w)-1/M) >= 0.
            charge=sum(rt(H.degree[u])/M-Q(H.degree[u],2)/M**2 for u in H[v])
            lower=(L-B/M).subs(D,dv)/M
            want=dv/(1+M*a.subs(D,dv))
            assert S.expand(I-charge).is_nonnegative
            assert S.expand(charge-lower).is_nonnegative
            assert S.expand(lower-want).is_positive
            checks+=1
        print("p,h,d,fold distance,exact fold surplus:",P,h,d,2*(h-i),surplus)
print("undirected charging checks:",checks)
```
