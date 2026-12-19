```python
import itertools as I, collections as C
import networkx as nx
from functools import lru_cache
from pysat.solvers import Glucose4, Minisat22

A=b'O|eKKA@oI@id[@F@?{cE@'
B=b'P|eKKA@oI@id[@F@?o_FH_oC'
H=b'Q|eKKE@_M?gBTD[?b_OKC?kcB_G'
cases=[
    (A,14,(5,11,8,7,15),64,0x23001500000),
    (B,8,(0,9,10,11,15),1664,0x504508005400),
    (B,8,(15,11,10,9,0),1664,0x5500608820000),
    (H,1,(2,13,12,11,10),11268,0x5ddceda006da0),
    (H,6,(16,17,7,0,5),32768,0x27000500000),
    (A,14,(7,8,11,5,6),32768,0x63000500000),
    (B,8,(0,9,10,11,15),128,0x64001500000),
    (B,5,(11,13,4,0,6),24592,0x50350c005400)
]
def canon(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
P=sorted({canon(t) for t in I.product(range(4),repeat=5)})
def wt(p):
    return (1,4,12,24,24)[len(set(p))]
def X(v,c):
    return 4*v+c+1
def seen_colors(g,col,v):
    return sum(1<<c for c in {col[w] for w in g[v]})
def passes(g,col,v):
    return seen_colors(g,col,v).bit_count()>=min(3,g.degree(v))
def make(case):
    code,h,path,u,_=case
    g=nx.from_graph6_bytes(code)
    n=len(g)
    pl,e=nx.check_planarity(g)
    assert pl and nx.node_connectivity(g)>=4
    seen=set()
    faces=[tuple(sorted(e.traverse_face(a,b,seen))) for a,b in e.edges() if (a,b) not in seen]
    assert all(len(f)==3 for f in faces)
    r=tuple(e.neighbors_cw_order(h))
    assert any(path==(s*2)[j:j+5] for s in (r,r[::-1]) for j in range(len(r)))
    fs=sorted(f for f in faces if h not in f)
    g.remove_node(h)
    old=set(g)
    marked=[f for f in fs if all(not(u>>v&1) for v in f)]
    assert {v for v in old if u>>v&1}==old-set(I.chain.from_iterable(marked))
    bd=set(fs)
    for k,f in enumerate(marked,n):
        g.add_edges_from((k,v) for v in f)
        bd.remove(f)
        bd.update(tuple(sorted((k,x,y))) for x,y in I.combinations(f,2))
    assert min(dict(g.degree()).values())>=3
    assert g.subgraph(path).number_of_edges()==4
    return g,path,bd,r,marked
parts=[make(c) for c in cases]
def exact_frontier(part):
    # All center colors are free. Only seam vertices omit their neighborhood tests.
    g,path,_,_,_=part
    cnf=[]
    for v in g:
        xs=[X(v,c) for c in range(4)]
        cnf.append(xs)
        cnf.extend([-a,-b] for a,b in I.combinations(xs,2))
        if v not in path:
            cnf.extend([X(w,c) for w in g[v] for c in pair]
                       for pair in I.combinations(range(4),2))
    front=[]
    strict=0
    calls=0
    for i,p in enumerate(P):
        records=[]
        with Glucose4(bootstrap_with=cnf+[[X(v,c)] for v,c in zip(path,p)]) as s:
            while s.solve():
                calls+=1
                model=s.get_model()
                col={v:next(c for c in range(4) if model[X(v,c)-1]>0) for v in g}
                assert tuple(col[v] for v in path)==p and all(passes(g,col,v) for v in g if v not in path)
                sets=tuple(seen_colors(g,col,v) for v in path)
                # A >=3-set is already sufficient, regardless of its members.
                cap=tuple(15 if z.bit_count()>=3 else z for z in sets)
                records=[t for t in records if not all((a&b)==a for a,b in zip(t[0],cap))]
                records.append((cap,sets,col))
                if cap==(15,)*5:
                    strict|=1<<i
                    break
                # Discard precisely profiles weakly dominated for future union tests.
                s.add_clause(sorted({X(w,c) for v,z in zip(path,cap) for w in g[v]
                                     for c in range(4) if not(z>>c&1)}))
        front.append(records)
    return strict,front,calls
fronts=[]
for i,part in enumerate(parts):
    strict,f,calls=exact_frontier(part)
    assert strict==cases[i][4],(i,hex(strict),hex(cases[i][4]))
    fronts.append(f)
    print("side",i,"marked",len(part[4]),"standalone/off-seam patterns",
          strict.bit_count(),sum(map(bool,f)),"nondominated profiles",sum(map(len,f)),
          "enumerated models",calls,flush=True)

def assemble(i,j):
    g,p,fs,r,_=parts[i]
    h,q,ts,t,_=parts[j]
    mp=dict(zip(q,p))
    mp.update((v,k) for k,v in enumerate(sorted(set(h)-set(q)),max(g)+1))
    G=nx.compose(g,nx.relabel_nodes(h,mp))
    faces=list(fs)+[tuple(sorted(mp[v] for v in f)) for f in ts]
    counts=C.Counter(tuple(sorted(z)) for f in faces for z in I.combinations(f,2))
    boundary=nx.Graph([ab for ab,k in counts.items() if k==1])
    assert len(set(faces))==len(faces) and set(counts.values())=={1,2}
    assert set(counts)=={tuple(sorted(z)) for z in G.edges()}
    assert len(G)==len(g)+len(h)-5 and len(G.edges)==len(g.edges)+len(h.edges)-4
    assert nx.check_planarity(G)[0] and nx.is_connected(boundary) and set(dict(boundary.degree()).values())=={2}
    assert len(boundary)==len(r)+len(t)-8 and len(G)-len(G.edges)+len(faces)==1
    return G,p,mp

def independent_patterns(G,path):
    # Independent encoding on the assembled graph: the three nonzero linear
    # forms on two color bits must each take both values in every open neighborhood.
    cnf=[]
    def Y(v,k): return 3*v+k+1
    for v in G:
        a,b,d=[Y(v,k) for k in range(3)]
        cnf.extend([[a,b,-d],[a,-b,d],[-a,b,d],[-a,-b,-d]])
        for k in range(3):
            xs=[Y(w,k) for w in G[v]]
            cnf.extend([xs,[-x for x in xs]])
    mask=0
    with Minisat22(bootstrap_with=cnf) as s:
        for i,p in enumerate(P):
            pins=[Y(v,k)*(1 if c>>k&1 else -1) for v,c in zip(path,p) for k in (0,1)]
            if s.solve(assumptions=pins): mask|=1<<i
    return mask

for i,j in I.combinations_with_replacement(range(len(cases)),2):
    if cases[i][4]&cases[j][4]: continue
    G,path,mp=assemble(i,j)
    mask=0
    witness=None
    for k,p in enumerate(P):
        for (_,S,c),(_,T,d) in I.product(fronts[i][k],fronts[j][k]):
            if all((a|b).bit_count()>=min(3,G.degree(v)) for v,a,b in zip(path,S,T)):
                col=c|{mp[v]:z for v,z in d.items()}
                assert all(passes(G,col,v) for v in G)
                assert tuple(seen_colors(G,col,v) for v in path)==tuple(a|b for a,b in zip(S,T))
                if witness is None: witness=(p,S,T,c,d)
                mask|=1<<k
                break
    assert independent_patterns(G,path)==mask
    print("join",i,j,"order",len(G),"passing patterns",mask.bit_count(),"labeled tuples",
          sum(wt(p) for k,p in enumerate(P) if mask>>k&1),"mask",hex(mask),flush=True)
    if (i,j)==(0,1) and witness:
        p,S,T,c,d=witness
        print("first verified repair: tuple",p,"actual neighbor sets as bit masks",S,T,
              "maps in increasing vertex order","".join(str(c[v]) for v in sorted(c)),
              "".join(str(d[v]) for v in sorted(d)))
```
