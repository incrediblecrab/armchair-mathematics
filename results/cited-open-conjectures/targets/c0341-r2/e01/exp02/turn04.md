```python
from collections import deque
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def example(seq, E):
    G = nx.cycle_graph(5)
    for v in seq:
        n = len(G)
        x,y = G[v]
        G.add_edges_from([(v,n),(n,n+1),(n+1,n+2),(n+2,x),(n+2,y)])
    H = G.copy()
    for u,v in E:
        n = len(H)
        H.remove_edge(u,v)
        H.add_edges_from([(u,n),(n,n+1),(n+1,v)])
    return H

def girths(H):
    B = nx.Graph()
    for u,v in H.edges:
        for i in [0,1]:
            B.add_edge((u,i),(v,1-i))
    odd = min((nx.shortest_path(B,(u,0),(u,1)) for u in H),key=len)
    girth = len(H)+1
    for u,v in list(H.edges):
        H.remove_edge(u,v)
        if nx.has_path(H,u,v):
            girth = min(girth,1+nx.shortest_path_length(H,u,v))
        H.add_edge(u,v)
    return girth,len(odd)-1,[v for v,p in odd]

def cyclic(H,a,b):
    # A residue r at v means v gets colors r,...,r+b-1 modulo a.
    var = lambda v,r: 1+v*a+r
    def exactly_one(S,L):
        S.add_clause(L)
        for i,x in enumerate(L):
            for y in L[:i]:
                S.add_clause([-x,-y])
    with Solver(name='g3') as S:
        for v in H:
            exactly_one(S,[var(v,r) for r in range(a)])
        if len(H)==a and a==27:
            # At the uniform bound every length-b window must contain b
            # starts; since gcd(a,b)=1 the starts are all different.
            for r in range(a):
                exactly_one(S,[var(v,r) for v in H])
        S.add_clause([var(0,0)])
        v = min(H[0])
        S.add_clause([var(v,r) for r in range(b,a//2+1)])
        for u,v in H.edges:
            for r in range(a):
                S.add_clause([-var(u,r)]+[var(v,(r+j)%a) for j in range(b,a-b+1)])
        S.conf_budget(18000)
        if S.solve_limited() is not True:
            return None
        M = set(S.get_model())
        r = [next(i for i in range(a) if var(v,i) in M) for v in range(len(H))]
        assert all(b <= (r[u]-r[v])%a <= a-b for u,v in H.edges)
        return r

for seq,E,a,b,w in [
    ((0,2,5,8),[(0,13),(2,16),(3,4),(5,6),(8,9)],27,11,[1]*27),
    ((0,2),[(0,1),(0,5),(1,7),(2,8)],12,5,[1,1,1,1,1,0,0,0,1,1,1,1,1,0,0,0,0,1,1])
]:
    H = example(seq,E)
    assert nx.check_planarity(H)[0]
    sets = list(nx.find_cliques(nx.complement(H)))
    M = max(sum(w[v] for v in I) for I in sets)
    alpha = max(map(len,sets))
    assert Fraction(sum(w),M)==Fraction(a,b)
    print("seq",seq,"E",E,"girth,odd girth,odd-cycle witness",girths(H),
          "alpha",alpha,"support",[i for i,x in enumerate(w) if x],
          "W",sum(w),"M",M,flush=True)
    r = cyclic(H,a,b)
    if r is not None:
        print("verified cyclic coloring",a,b,"start residues",r,flush=True)
        continue
    tight = [I for I in sets if sum(w[v] for v in I)==M]
    A = np.array([[int(v in I) for I in tight] for v in range(len(H))])
    lp = linprog(np.ones(len(tight)), A_ub=-A, b_ub=-np.ones(len(H)),method='highs-ds')
    assert lp.success
    q = [Fraction(float(x)).limit_denominator(10**6) for x in lp.x]
    d = lcm(*(x.denominator for x in q))
    cols = [(int(x*d),sum(1<<v for v in I)) for x,I in zip(q,tight) if x]
    assert all(c>0 and all(not ((mask>>u)&(mask>>v)&1) for u,v in H.edges)
               for c,mask in cols)
    cover = min(sum(c for c,mask in cols if mask>>v&1) for v in H)
    total = sum(c for c,mask in cols)
    assert Fraction(total,cover)==Fraction(a,b)
    print("exact coloring (palette,demand)",(total,cover),
          "independent masks in hex with multiplicity",
          [(hex(mask),c) for c,mask in cols],flush=True)
```
