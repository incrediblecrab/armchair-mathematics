```python
from fractions import Fraction
import networkx as nx

def certify_extremizer(k):
    q = 2*k + 1
    A = [1+i for i in range(5)]
    B = [6+i for i in range(5)]
    unit = ([(0,v) for v in A] + [(11,v) for v in B]
            + [(A[i],B[i]) for i in range(5)]
            + [(A[(i+1)%5],B[i]) for i in range(5)])
    long = [(R[i],R[(i+1)%5]) for R in (A,B) for i in range(5)]
    G = nx.Graph(unit)
    paths = []
    for j,(u,v) in enumerate(long):
        path = [u] + list(range(12+2*k*j,12+2*k*(j+1))) + [v]
        nx.add_path(G,path)
        paths.append(path)
    assert nx.check_planarity(G)[0]
    parity = nx.Graph()
    for u,v in G.edges:
        for t in (0,1):
            parity.add_edge((u,t),(v,1-t))
    odd_girth = min(nx.shortest_path_length(parity,(v,0),(v,1)) for v in G)
    assert odd_girth == q+2

    # An explicit coloring, including all private path vertices.
    palette, demand = 10*k+11, 5*k+3
    classes = []
    for pole,R in [(0,B),(11,A)]:
        classes.extend([{pole,*R} for _ in range(5*k-2)])
        classes.extend([{pole,R[i],R[(i+1)%5],R[(i+3)%5]} for i in range(5)])
    classes.extend([{A[i],A[(i+1)%5],B[(i+2)%5],B[(i+3)%5]} for i in range(5)])
    assert len(classes)==palette
    colors = {v:{j for j,S in enumerate(classes) if v in S} for v in range(12)}
    allcolors = set(range(palette))
    for path in paths:
        X,Y = colors[path[0]],colors[path[-1]]
        drop,add = sorted(X & Y),sorted(allcolors-X-Y)
        assert len(drop)==5*k and len(add)>=5*k
        for j in range(k):
            J = slice(5*j,5*j+5)
            Z = (X-set(drop[J])) | set(add[J])
            colors[path[2*j+1]] = allcolors-X-Z
            colors[path[2*j+2]] = Z
            X = Z
    assert set(colors)==set(G)
    assert all(len(S)==demand for S in colors.values())
    assert all(colors[u].isdisjoint(colors[v]) for u,v in G.edges)

    # Weight 2 on both rings' ten terminals, 1 everywhere else.
    w = {v:1+int(v in A+B) for v in G}
    alpha = 0
    admissible = 0
    for s in range(4096):
        on = lambda v:(s>>v)&1
        if any(on(u) and on(v) for u,v in unit):
            continue
        admissible += 1
        value = sum(w[v]*on(v) for v in range(12))
        for path in paths:
            skip,take = 0,None
            for i,v in enumerate(path[1:-1],1):
                allowed = not ((i==1 and on(path[0])) or (i==q-1 and on(path[-1])))
                skip,take = max(skip,take) if take is not None else skip, skip+w[v] if allowed else None
            value += max(skip,take) if take is not None else skip
        alpha = max(alpha,value)
    chi = Fraction(sum(w.values()),alpha)
    assert chi==Fraction(palette,demand)
    print(dict(k=k,vertices=len(G),edges=G.number_of_edges(),odd_girth=odd_girth,
               terminal_masks_admissible=admissible,total_weight=sum(w.values()),
               alpha_w=alpha,verified_coloring=(palette,demand),chi_f=str(chi),
               gap_to_conjecture=str(Fraction(q,k)-chi)))

for k in (2,3):
    certify_extremizer(k)
```
