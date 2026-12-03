```python
from collections import Counter
import networkx as nx
import sympy as S

Q, rt = S.Rational, S.sqrt
def weight(G, edges):
    return sum(m/rt(d) for d,m in
               Counter(G.degree[a]*G.degree[b] for a,b in edges).items())
def positive(x):
    return S.expand(x).is_positive is True

folds = disconnected = drops = rises = checks = repairs = 0
for d in (18, 27, 36):
    for separated in (False, True):
        for h in (4, 5, 8):
            # The edges U--3 bypass one path vertex: h+1 is the endpoint label.
            tip = h+1
            G = nx.path_graph(tip+1)
            U = list(range(tip+1,tip+d))
            G.add_edges_from(nx.complete_graph([1]+U).edges)
            G.add_edges_from((0,z) for z in U)
            G.add_edges_from((2,z) for z in U[:4])
            G.add_edges_from((3,z) for z in U[:2])
            if separated:
                V=list(range(tip+d,tip+d+6))
                G.add_edges_from(nx.complete_graph(V).edges)
                G.add_edges_from((0,z) for z in V)
            lev = nx.single_source_shortest_path_length(G,0)
            P = [0,U[0]]+list(range(3,tip+1))
            assert lev[tip]==max(lev.values())==len(P)-1==h
            assert min(G.degree[z] for z in set(G)-set(P))>=5
            N=set(G[0])
            E=[(a,b) for a,b in G.edges if a and b]
            def clone(a, sheet):
                return (a, 0 if a in N else sheet)
            F=nx.Graph()
            for sheet in (0,1):
                F.add_edges_from((clone(a,sheet),clone(b,sheet)) for a,b in E)
            rf=weight(F,F.edges)
            M=rt(max(G.degree[z] for z in G if 0<lev[z]<=2))
            s=sum(1/rt(G.degree[z]) for z in N)
            assert positive(4*M*s*(weight(G,E)-rf/2)-len(N)**2+2*s*s)
            assert nx.shortest_path_length(F,(tip,0),(tip,1))==2*(h-1)
            assert positive(rf-(h-2+rt(2)))
            folds+=1
            disconnected+=int(not nx.is_connected(F))
            drops+=int(any(F.degree[z,0]<G.degree[z] for z in N))
            rises+=int(any(F.degree[z,0]>G.degree[z] for z in N))
            for v in (1,U[0],U[-1]):
                D=G.degree[v]
                assert D>=18
                for j in (2,h-1):
                    i=min(j+2,h)
                    M=rt(max(G.degree[z] for z in G if 0<lev[z]<=i))
                    arcs=set()
                    for z in set(G[v])-{0}:
                        arcs.update((z,w) for w in set(G[z])-{0})
                        if 0 in G[z]:
                            assert (v,z) not in arcs
                            arcs.add((v,z))
                            repairs+=1
                    assert all(0<lev[a]<=i and 0<lev[b]<=i for a,b in arcs)
                    lower=(20*D-42)/(9*M)
                    assert positive(weight(G,arcs)-lower)
                    assert positive(lower-D/(1+M*(Q(9,20)+Q(11,10)/D)))
                    checks+=1
print("fold checks, disconnected, some degree drops, some degree rises:",
      folds,disconnected,drops,rises)
print("local checks, omitted directed root incidences replaced:",checks,repairs)

# Exact general fold coefficients, including the case c=0 (no mixed edge).
b,c=S.symbols("b c", nonnegative=True)
d,q=1+b+c,b+2*c
print("fold endpoint identity:",
      S.factor(c*(1-d/q)/2+b*(1-d/(2*q))/2-(d-2)/4))
print("mixed coefficient numerator when c>=1:", S.expand(q-d))
print("shared coefficient numerator when b>=1:", S.expand(2*q-d))

print("root budget base slack:",Q(3,4)-1/rt(2),
      "scaled derivative floor:",Q(19,16)/rt(2)-Q(1,2),
      "terminal additive slack:",Q(17,12)-rt(2))
```
