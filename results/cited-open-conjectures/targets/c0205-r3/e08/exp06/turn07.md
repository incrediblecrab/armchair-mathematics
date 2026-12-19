```python
from itertools import combinations
from collections import Counter
import networkx as nx

def mask(xs):
    return sum(1 << x for x in xs)

def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def transpose(R):
    return tuple(mask(u for u,r in enumerate(R) if r >> v & 1)
                 for v in range(len(R)))

# Can split deletions ever rescue a heavy arc that has no root-on-shore
# witness? Normalize e=(0,s-1), the near shore U to an initial segment,
# and the local deletion set T to the next t vertices. The far side is
# on W; transpose handles the other orientation. For fixed U,T,O,I it
# suffices to test the maximal private graph: add every nonloop arc
# except the prohibited U->W arcs. This preserves the proposed witness,
# only increases degrees, and cannot destroy strong 3-connectivity.
def strong_ports(R, triples):
    # All private Y must satisfy the exact directed neighborhood bound.
    # This half tests cuts whose tail shore does not contain the root.
    s = len(R)
    full = (1 << s)-1
    union = [0]*(1 << s)
    needs = []
    for Y in range(1,1 << s):
        b = Y & -Y
        union[Y] = union[Y ^ b] | R[b.bit_length()-1]
        deficit = min(3,s+1-Y.bit_count()) - (union[Y] & (full ^ Y)).bit_count()
        if deficit > 1:
            return []
        if deficit == 1:
            needs.append(Y)
    return [p for p in triples if all(p & Y for Y in needs)]

for s in (9,10,11):
    full = (1 << s)-1
    v = s-1
    triples = [mask(c) for c in combinations(range(s),3)]
    counts = Counter()
    best = None
    for t in (0,1):  # positive far cost, t + far cost <= 2
        for size in range(1,s-t):
            U = (1 << size)-1
            T = ((1 << t)-1) << size
            W = full ^ U ^ T
            R = tuple(((full ^ (1 << u)) & (~W if u<size else full))
                      | ((1 << v) if u==0 else 0) for u in range(s))
            RT = transpose(R)
            Os = strong_ports(R,triples)
            Is = [I for I in strong_ports(RT,triples)
                  if RT[v].bit_count()+((I>>v)&1)>3]
            for O in Os:
                P = U & O
                c = P.bit_count()
                if not Is or not (1 <= c <= 2-t):
                    continue
                heavy = R[0].bit_count()+(O&1)>3
                counts[t,c,heavy,bool(O&1)] += len(Is)
                if not heavy:
                    continue
                # Moving all exposed local ports from U into the separator
                # must retain BOTH endpoints and leave the root on W.
                newU, newT = U ^ P, T | P
                assert newU & 1 and not (newU & O) and newT.bit_count() <= 2
                assert [(u,w) for u in ids(newU) for w in ids(R[u] & W)] == [(0,v)]
                item = (size,t,O,Is[0],R,U,T,newU,newT)
                if best is None or item < best:
                    best = item
    print("rooted order",s,"normalized maximal completions by"
          " (|T|,far cost,heavy,tail in O):",sorted(counts.items()),
          "heavy conversion failures",sum(z for (t,c,h,b),z in counts.items() if h and b),
          flush=True)
    if s==9:
        print("example (|U|,t,O,I,private rows,U,T,converted U,converted T)",best,flush=True)

# Independent path-packing audit of one actual unrooted splice from turn 2.
R = (22,37,73,7,680,2256,4234,120,10752,21504,35072,1792,3328,98817,204802,
     201728,184320,24836)
G = nx.DiGraph()
G.add_nodes_from(range(len(R)))
G.add_edges_from((u,v) for u,r in enumerate(R) for v in ids(r))
heavy = [(u,v) for u,v in G.edges if G.out_degree(u)>3 and G.in_degree(v)>3]
D = [S for k in range(3) for S in combinations(range(18),k)]
assert all(nx.is_strongly_connected(G.subgraph(set(G)-set(S))) for S in D)
packings = []
cross_cuts = []
for u,v in heavy:
    if (u<8)==(v<8):
        H=G.copy()
        H.remove_edge(u,v)
        paths=list(nx.node_disjoint_paths(H,u,v,cutoff=3))
        assert len(paths)==3
        interiors=[set(p[1:-1]) for p in paths]
        assert sum(map(len,interiors))==len(set.union(*interiors))
        packings.append(((u,v),paths))
    else:
        S={a for a,b in heavy if (a<8)==(u<8) and (b<8)==(v<8) and a!=u}
        U={a for a in G if (a<8)==(u<8)}-S
        W=set(G)-U-S
        assert len(S)==2 and [(a,b) for a,b in G.edges if a in U and b in W]==[(u,v)]
        cross_cuts.append(((u,v),sorted(S)))
print("explicit 8+10 assembly rows",R,"strong deletion sets",len(D),
      "degree pairs (out,in)",sorted(Counter((G.out_degree(u),G.in_degree(u)) for u in G).items()),
      "arc count",G.number_of_edges(),"crossing heavy witnesses",cross_cuts,
      "number of internal heavy arcs with three bypasses",len(packings),
      "first bypass certificate",packings[0],flush=True)
```
