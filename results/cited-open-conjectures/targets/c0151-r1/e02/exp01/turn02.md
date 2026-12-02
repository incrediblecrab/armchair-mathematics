```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

# A partition into independent sets (cost 1) and triangle-free graphs (cost 2)
# certifies ALL cell weights if its total cost is omega. Cross edges need not
# be complete: in the join PSD certificate a missing cross edge contributes
# (-1/omega)^2 instead of (1-1/omega)^2, which can only improve the bound.
cyc = nx.cycle_graph(5)
@lru_cache(None)
def h(a,b):
    return sum(1 if i==j or cyc.has_edge(i,j) else -1
               for i in range(5) if a>>i&1 for j in range(5) if b>>j&1)
def prod(a,b):
    c = h(abs(a),abs(a))*h(abs(b),abs(b))
    r = isqrt(c)
    z = h(abs(a),abs(b)) - (r if a*b>0 else -r)
    return z//2 if r*r==c and z in (0,2) else None
extra = [s*b for b in range(1,32) if h(b,b)>0 for s in (1,-1)]
K = nx.Graph()
K.add_nodes_from(extra)
K.add_edges_from((a,b) for a,b in combinations(extra,2) if prod(a,b)!=None)
acts = [{a: flip*(1 if a>0 else -1)*sum(1<<((k+di*j)%5)
                for j in range(5) if abs(a)>>j&1) for a in extra}
        for k in range(5) for di in (1,-1) for flip in (1,-1)]
def canon(S):
    return min(tuple(sorted(f[a] for a in S)) for f in acts)
full = sorted({canon(S) for S in nx.find_cliques(K)})
def graph(S):
    G = cyc.copy()
    for i,a in enumerate(S,5):
        G.add_node(i)
        G.add_edges_from((i,j) for j in range(5) if abs(a)>>j&1)
    G.add_edges_from((i,j) for i,j in combinations(range(5,len(G)),2)
                     if prod(S[i-5],S[j-5])==1)
    return G
three = [(-31,),(-30,-29,-22,-21,-11),(-30,-26,-22,-21,-11),
         (-30,-29,-22,-21,-8,1,2),(-30,-29,-22,-11,1),
         (-26,-22,-21,-13,-11),(-30,-26,-22,-21,-8,1,2),
         (-30,-26,-22,-12,-8,-4,1,2),(-30,-26,-11,-4,1,2),
         (-28,),(-26,-24,-16,-8,1,2,3,11),(-26,-22,-21,-8,2,4),
         (-26,-22,-21,-8,4,8),(-26,-22,-8,-4,2,4),
         (-26,-21,-16,-8,4,8),(-26,-17,-16,-1,4,8,22),
         (-26,-16,-8,1,11,16),(-26,-16,-8,8,16)]
def data(G):
    n=len(G); allv=(1<<n)-1
    N=[sum(1<<j for j in G[i]) for i in range(n)]
    om=[0]*(allv+1)
    for m in range(1,allv+1):
        b=m&-m; r=m^b
        om[m]=max(om[r],1+om[r&N[b.bit_length()-1]])
    return N,om
def sub(m):
    j=m
    while j:
        yield j
        j=(j-1)&m
def split(m,om):
    if om[m]<=2:
        return (m,)
    for u in sub(m):
        v=m^u
        if om[u]<=2 and om[u]+om[v]==om[m]:
            p=split(v,om)
            if p is not None:
                return (u,)+p
four=[S for S in full if max(map(len,nx.find_cliques(graph(S))))==4]
print("omega=4 maximal rooted templates:",len(four))
fail=[]
for k,ss in [(3,three),(4,four)]:
    counts=Counter()
    for S in ss:
        G=graph(S); N,om=data(G); m=(1<<len(G))-1
        assert om[m]==k
        p=split(m,om)
        if p:
            counts[tuple(sorted(om[b] for b in p))]+=1
            if k==3 and S in [(-30,-29,-22,-21,-11),(-30,-29,-22,-21,-8,1,2),
                  (-30,-29,-22,-11,1),(-26,-22,-21,-13,-11),(-30,-26,-11,-4,1,2)]:
                print("hard template partition",S,[[i for i in G if b>>i&1] for b in p])
        else:
            counts["no partition"]+=1
            fail.append((k,S))
            bad=[b for b in range(1,m+1) if om[b]==k and split(b,om) is None]
            mins=[b for b in bad if all(om[b^(1<<i)]<k or
                    split(b^(1<<i),om) is not None for i in G if b>>i&1)]
            print("NO PARTITION",k,S,"minimal obstructions by (order,edges):",
                  dict(Counter((b.bit_count(),G.subgraph(i for i in G if b>>i&1).number_of_edges()) for b in mins)))
    print("partition counts",k,dict(counts))

# Exact spectra on targeted weight rays of the remaining supports.
# Give each maximum clique weight t per cell, all other cells weight 1.
# Use integer principal minors grouped by degree for the six-root polynomial.
x=sp.Symbol("x")
for k,S in fail:
    G=graph(S); n=len(G); A=sp.Matrix(nx.to_numpy_array(G,dtype=int).tolist())
    cl=[tuple(c) for c in nx.find_cliques(G) if len(c)==k]
    seen=set(); best=None; num=0
    for c in cl:
        w=[1+(i in c) for i in G]
        # Instead of expanding principal minors, interpolate each coefficient
        # of det(xI-AW(t)) in t; its degree is at most the clique size.
        ps=[]
        for t in range(k+1):
            W=sp.diag(*(t if i in c else 1 for i in G))
            ps.append((A*W).charpoly(x).all_coeffs()[:7])
        key=tuple(tuple(row) for row in ps)
        if key in seen: continue
        seen.add(key)
        for t in [1,8,64,512]:
            coeff=[sum(ps[j][i]*sp.prod(sp.Rational(t-l,j-l) for l in range(k+1) if l!=j)
                       for j in range(k+1)) for i in range(7)]
            poly=sp.Poly.from_list(coeff,x)
            roots=poly.intervals(eps=sp.Rational(1,10**9))
            pos=[(a,b,r) for (a,b),r in roots if a>0]
            assert sum(r for _,_,r in pos)==3
            order=n+k*(t-1); B=sp.Rational((k-1)*order,k)**2
            L=sum(r*a*a for a,b,r in pos)-B; U=sum(r*b*b for a,b,r in pos)-B
            assert U<0 or L>0
            num+=1
            if L>0: print("VIOLATION",S,c,t,roots,L,U)
            if best is None or U/order**2>best[0]:
                best=(U/order**2,L/order**2,c,t,poly.as_expr())
    print("residual exact tests",S,num,"closest normalized D (upper,lower,clique,t,poly)",best)
```
