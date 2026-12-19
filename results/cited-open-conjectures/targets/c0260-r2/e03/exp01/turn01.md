```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="fourcut-"))
src = r'''
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
import networkx as nx
from pysat.solvers import Glucose4

seeds = {
    584: "kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W",
    560: "kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W",
    588: "k`c?@GUAo??@O@??????Q?@W?Ao?????C?G@??G???????Q???U???J???O????O????C_???G???@G???@?????O????AOC???B?????UO???????????o?????GG???????O?????????AO?????Ao?????@W"
}
def edge(u,v):
    return (u,v) if u<v else (v,u)
def edges(g):
    return sorted(edge(u,v) for u,v in g.edges)
def cuts(g):
    # A set of edges is a cut-space vector iff its parity on every basis cycle is zero.
    es = edges(g)
    col = dict.fromkeys(es,0)
    for k,cy in enumerate(nx.cycle_basis(g)):
        for a,b in zip(cy,cy[1:]+cy[:1]):
            col[edge(a,b)] |= 1<<k
    bins = defaultdict(list)
    for a,b in combinations(range(len(es)),2):
        bins[col[es[a]]^col[es[b]]].append((a,b))
    for group in bins.values():
        for (a,b),(c,d) in combinations(group,2):
            if b>=c:  # retain only the split (smallest two | largest two)
                continue
            cut = [es[i] for i in (a,b,c,d)]
            h = g.copy()
            h.remove_edges_from(cut)
            parts = list(nx.connected_components(h))
            if len(parts)!=2 or any(h.subgraph(s).number_of_edges()<len(s) for s in parts):
                continue
            if any((u in parts[0])==(v in parts[0]) for u,v in cut):
                continue
            yield cut,parts

def verify(g,colors):
    assert set(colors)==set(edges(g)) and all(c in range(6) for c in colors.values())
    for c in range(6):
        es = {e for e in colors if colors[e]==c}
        ends = {v for e in es for v in e}
        assert len(ends)==2*len(es)
        if c>=2:
            assert set(edges(g.subgraph(ends)))==es

def encoding(g):
    es = edges(g)
    def x(i,c): return 6*i+c+1
    cnf = []
    for i in range(len(es)):
        cnf.append([x(i,c) for c in range(6)])
        cnf.extend([-x(i,c),-x(i,d)] for c,d in combinations(range(6),2))
    inc = defaultdict(set)
    for i,(u,v) in enumerate(es):
        inc[u].add(i)
        inc[v].add(i)
    adj = [(inc[u]|inc[v])-{i} for i,(u,v) in enumerate(es)]
    for i,near in enumerate(adj):
        two = near.union(*(adj[j] for j in near))
        for j in two:
            if j>i:
                cnf.extend([-x(i,c),-x(j,c)] for c in range(0 if j in near else 2,6))
    return es,cnf

def pendant(h):
    p = sorted(v for v,d in h.degree if d==2)
    assert len(p)==len(set(p))==4 and all(d in (2,3) for _,d in h.degree)
    g = h.copy()
    g.add_edges_from((v,len(h)+i) for i,v in enumerate(p))
    return g,p

def sufficient(h):
    g,p = pendant(h)
    es,cnf = encoding(g)
    ass = []
    for i,(u,v) in enumerate(es):
        if v>=len(h):
            ass.append(6*i+1)               # all pendants ordinary 0
        elif u in p or v in p:
            ass.extend((-(6*i+5),-(6*i+6))) # only strong 2,3 at ports
    with Glucose4(bootstrap_with=cnf) as s:
        if not s.solve(assumptions=ass):
            return None
        pos = set(l for l in s.get_model() if l>0)
    col = {e:next(c for c in range(6) if 6*i+c+1 in pos) for i,e in enumerate(es)}
    verify(g,col)
    assert all(col[v,len(h)+i]==0 for i,v in enumerate(p))
    assert all(col[e] not in (4,5) for e in edges(h) if set(e).intersection(p))
    return col

def glue(h,k,perm):
    p = sorted(v for v,d in h.degree if d==2)
    q = sorted(v for v,d in k.degree if d==2)
    g = nx.disjoint_union(h,k)
    # nx.disjoint_union labels by iteration order; check the explicit labeling instead.
    g = nx.Graph()
    g.add_edges_from(edges(h))
    g.add_edges_from((len(h)+u,len(h)+v) for u,v in edges(k))
    cut = [(u,len(h)+q[j]) for u,j in zip(p,perm)]
    g.add_edges_from(cut)
    assert len(g)==len(h)+len(k) and all(d==3 for _,d in g.degree)
    return g,cut

def from_witnesses(h,k,ch,ck,perm):
    g,cut = glue(h,k,perm)
    swap = (0,1,4,5,2,3)
    col = {e:ch[e] for e in edges(h)}
    col.update({(len(h)+u,len(h)+v):swap[ck[u,v]] for u,v in edges(k)})
    col.update(dict.fromkeys(cut,0))
    verify(g,col)
    return ''.join(str(col[e]) for e in edges(g))

def fragment_catalog(graphs):
    hs,orig,buckets = [],[],defaultdict(list)
    counts = {}
    for key,g in graphs.items():
        count = 0
        for cut,parts in cuts(g):
            assert len({u for e in cut for u in e})==8, (key,cut)
            count += 1
            for part in parts:
                vs = sorted(part)
                h = nx.relabel_nodes(g.subgraph(vs),dict(zip(vs,range(len(vs)))),copy=True)
                fp = (len(h),nx.weisfeiler_lehman_graph_hash(h,iterations=8))
                if any(nx.is_isomorphic(h,hs[i]) for i in buckets[fp]):
                    continue
                buckets[fp].append(len(hs))
                hs.append(h)
                orig.append((key,vs))
        counts[key] = count
    return hs,orig,counts

def first():
    gs = {key:nx.from_graph6_bytes(s.encode()) for key,s in seeds.items()}
    assert all(len(g)==44 and all(d==3 for _,d in g.degree) for g in gs.values())
    hs,orig,counts = fragment_catalog(gs)
    ws = [sufficient(h) for h in hs]
    pairs = [(i,j) for i,j in combinations_with_replacement(range(len(hs)),2)
             if len(hs[i])+len(hs[j])>44]
    ok = [(i,j) for i,j in pairs if ws[i] is not None and ws[j] is not None]
    print("Cyclic matching cuts by seed:",counts)
    print("Nonisomorphic fragments by (order, sufficient condition):",
          sorted(Counter((len(h),w is not None) for h,w in zip(hs,ws)).items()))
    print("Previously excluded unordered pairs by order:",
          sorted(Counter(len(hs[i])+len(hs[j]) for i,j in pairs).items()))
    print("Pairs settled for all 24 bijections:",len(ok),"of",len(pairs))
    print("Unsettled fragment indices:",[i for i,w in enumerate(ws) if w is None])
    if ok:
        i,j = max(ok,key=lambda ij: (len(hs[ij[0]])+len(hs[ij[1]])<=70,
                                      len(hs[ij[0]])+len(hs[ij[1]])))
        perm = (2,0,3,1)
        print("Example: (seed, retained vertices) on each side:",orig[i],orig[j])
        print("Order, zero-based port permutation, verified full-graph color digits:",
              len(hs[i])+len(hs[j]),perm,from_witnesses(hs[i],hs[j],ws[i],ws[j],perm))
    return hs,orig,ws
'''
(work/"fourcut.py").write_text(src)
print("Private work directory:",work,flush=True)
exec(compile(src,str(work/"fourcut.py"),"exec"))
hs,orig,ws = first()
```
