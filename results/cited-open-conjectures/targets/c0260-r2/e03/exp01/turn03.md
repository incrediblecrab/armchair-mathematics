```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from time import monotonic
import base64, json, warnings, zlib
import networkx as nx
from pysat.solvers import Glucose4

warnings.filterwarnings("ignore", message="The hashes produced.*")
start = monotonic()
seeds = {
    584: "kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W",
    560: "kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W",
    588: "k`c?@GUAo??@O@??????Q?@W?Ao?????C?G@??G???????Q???U???J???O????O????C_???G???@G???@?????O????AOC???B?????UO???????????o?????GG???????O?????????AO?????Ao?????@W",
}
P = list(permutations(range(4)))
def edge(a,b):
    return (a,b) if a<b else (b,a)
def edges(g):
    return sorted(edge(a,b) for a,b in g.edges())
def serial(g):
    h = nx.Graph()
    h.add_nodes_from(range(len(g)))
    h.add_edges_from(edges(g))
    return nx.to_graph6_bytes(h,header=False).decode().strip()
def pack(obj):
    return base64.b85encode(zlib.compress(json.dumps(obj,separators=(",",":")).encode(),9)).decode()
def cols(g):
    es = edges(g)
    col = dict.fromkeys(es,0)
    for k,cy in enumerate(nx.cycle_basis(g)):
        for u,v in zip(cy,cy[1:]+cy[:1]):
            col[edge(u,v)] |= 1<<k
    return es,col

def cutparts(g):
    es,col = cols(g)
    bins = defaultdict(list)
    for a,b in combinations(range(len(es)),2):
        bins[col[es[a]]^col[es[b]]].append((a,b))
    for group in bins.values():
        for (a,b),(c,d) in combinations(group,2):
            if b>=c:
                continue
            cut = [es[i] for i in (a,b,c,d)]
            h = g.copy()
            h.remove_edges_from(cut)
            parts = list(nx.connected_components(h))
            if len(parts)!=2 or any(h.subgraph(s).number_of_edges()<len(s) for s in parts):
                continue
            if any((u in parts[0])==(v in parts[0]) for u,v in cut):
                continue
            assert len({u for e in cut for u in e})==8
            yield parts

def census_member(g):
    n = len(g)
    assert n==44 and all(d==3 for _,d in g.degree)
    adj = [sum(1<<v for v in g[u]) for u in range(n)]
    for u,v in combinations(range(n),2):
        k = (adj[u]&adj[v]).bit_count()
        if k>=2 or (k and adj[u]&(1<<v)):
            return False
    if not nx.is_connected(g):
        return False
    mate = [-1]*n
    best = n+1
    def search(rem):
        nonlocal best
        if not rem:
            unseen = (1<<n)-1
            odd = 0
            while unseen:
                a = (unseen&-unseen).bit_length()-1
                u,prev = a,-1
                size = 0
                while True:
                    unseen ^= 1<<u
                    size += 1
                    options = adj[u]^(1<<mate[u])
                    if prev>=0:
                        options ^= 1<<prev
                    prev,u = u,(options&-options).bit_length()-1
                    if u==a:
                        break
                odd += size%2
            best = min(best,odd)
            return best<4
        bit = rem&-rem
        u = bit.bit_length()-1
        tail = rem^bit
        opts = adj[u]&tail
        while opts:
            b = opts&-opts
            opts ^= b
            v = b.bit_length()-1
            mate[u],mate[v] = v,u
            if search(tail^b):
                return True
        return False
    if search((1<<n)-1) or best!=4:
        return False
    es,col = cols(g)
    by = {v:e for e,v in col.items()}
    if 0 in by or len(by)!=len(es):
        return False
    for a,b in combinations(es,2):
        c = by.get(col[a]^col[b])
        if c is not None and not (set(a)&set(b)&set(c)):
            return False
    return True

def invariant(g):
    for v in g:
        dist = Counter(nx.single_source_shortest_path_length(g,v).values())
        g.nodes[v]["pr"] = tuple(dist[i] for i in range(len(dist)))
    return tuple(sorted(g.nodes[v]["pr"] for v in g))
def same(a,b):
    return a["pr"]==b["pr"]
def ports(h):
    p = tuple(sorted(v for v,d in h.degree if d==2))
    assert len(set(p))==4 and all(d in (2,3) for _,d in h.degree)
    return p
def glue(h,k,perm):
    p,q,n = ports(h),ports(k),len(h)
    g = nx.Graph()
    g.add_nodes_from(range(n+len(k)))
    g.add_edges_from(edges(h))
    g.add_edges_from((n+u,n+v) for u,v in edges(k))
    cut = [(u,n+q[j]) for u,j in zip(p,perm)]
    g.add_edges_from(cut)
    assert all(d==3 for _,d in g.degree)
    return g,cut

parents,hs,autos,cutcounts = [],[],[],[]
pb,hb = defaultdict(list),defaultdict(list)
def accept(g,seed=False):
    if not seed and not census_member(g):
        return
    fp = invariant(g)
    if any(nx.is_isomorphic(g,h,node_match=same) for h in pb[fp]):
        return
    pb[fp].append(g)
    parents.append(g)
    count = 0
    for parts in cutparts(g):
        count += 1
        for part in parts:
            vs = sorted(part)
            h = nx.relabel_nodes(g.subgraph(vs),dict(zip(vs,range(len(vs)))),copy=True)
            p = ports(h)
            key = invariant(h)
            if any(nx.is_isomorphic(h,hs[i],node_match=same) for i in hb[key]):
                continue
            hb[key].append(len(hs))
            hs.append(h)
            autos.append({tuple(p.index(f[u]) for u in p)
                          for f in nx.isomorphism.GraphMatcher(h,h,node_match=same).isomorphisms_iter()})
    cutcounts.append(count)
    assert count>0

for txt in seeds.values():
    accept(nx.from_graph6_bytes(txt.encode()),True)

# Only recover the inventory here; do not test any order-44 coloring.
done = set()
while len(parents)<31 and monotonic()-start<140:
    todo = [(i,j) for i,j in combinations_with_replacement(range(len(hs)),2)
            if len(hs[i])+len(hs[j])==44 and (i,j) not in done]
    if not todo:
        break
    for i,j in todo:
        done.add((i,j))
        seen = set()
        for perm in P:
            if perm in seen:
                continue
            seen.update(tuple(b[perm[a[k]]] for k in range(4)) for a in autos[i] for b in autos[j])
            g,_ = glue(hs[i],hs[j],perm)
            accept(g)
            if len(parents)==31:
                break
        if len(parents)==31 or monotonic()-start>=140:
            break

if len(parents)<31:
    for old in parents:
        for (a,b),(c,d) in combinations(edges(old),2):
            if len({a,b,c,d})<4:
                continue
            for x,y in ((c,d),(d,c)):
                if old.has_edge(a,x) or old.has_edge(b,y):
                    continue
                g = old.copy()
                g.remove_edges_from(((a,b),(c,d)))
                g.add_edges_from(((a,x),(b,y)))
                accept(g)
                if len(parents)==31:
                    break
            if len(parents)==31 or monotonic()-start>=175:
                break
        if len(parents)==31 or monotonic()-start>=175:
            break

print("Parent/total cyclic matching cut/nonisomorphic fragment counts:",
      len(parents),sum(cutcounts),len(hs),"elapsed",round(monotonic()-start,1),flush=True)
print("Rebuildable parent pool (zlib/base85 JSON of graph6):",pack([serial(g) for g in parents]),flush=True)

def encode(g):
    es = edges(g)
    cnf = []
    def x(i,c): return 6*i+c+1
    inc = defaultdict(set)
    for i,(u,v) in enumerate(es):
        cnf.append([x(i,c) for c in range(6)])
        cnf.extend([-x(i,c),-x(i,d)] for c,d in combinations(range(6),2))
        inc[u].add(i)
        inc[v].add(i)
    adj = [(inc[u]|inc[v])-{i} for i,(u,v) in enumerate(es)]
    for i,near in enumerate(adj):
        for j in near.union(*(adj[k] for k in near)):
            if j>i:
                cnf.extend([-x(i,c),-x(j,c)] for c in range(0 if j in near else 2,6))
    return es,cnf
def verify(g,col):
    assert set(col)==set(edges(g)) and all(c in range(6) for c in col.values())
    for c in range(6):
        es = {e for e in col if col[e]==c}
        vs = {v for e in es for v in e}
        assert len(vs)==2*len(es)
        if c>=2:
            assert set(edges(g.subgraph(vs)))==es
def decode(es,pos,offset=0):
    return {e:next(c for c in range(6) if offset+6*i+c+1 in pos) for i,e in enumerate(es)}
def prepare(h):
    p,n = ports(h),len(h)
    g = h.copy()
    g.add_edges_from((v,n+i) for i,v in enumerate(p))
    es,cnf = encode(g)
    D = [es.index((v,n+i)) for i,v in enumerate(p)]
    A = [[i for i,(u,v) in enumerate(es) if v<n and w in (u,v)] for w in p]
    assert all(len(a)==2 for a in A)
    ass = [6*i+1 for i in D]+[-(6*i+c+1) for a in A for i in a for c in (4,5)]
    w = None
    with Glucose4(bootstrap_with=cnf) as s:
        if s.solve(assumptions=ass):
            w = decode(es,{l for l in s.get_model() if l>0})
            verify(g,w)
            assert all(w[es[i]]==0 for i in D)
            assert all(w[es[i]]<4 for a in A for i in a)
    return es,cnf,D,A,w

data = [prepare(h) for h in hs]
pairs = [(i,j) for i,j in combinations_with_replacement(range(len(hs)),2)
         if len(hs[i])+len(hs[j])>44]
byorder = lambda seq: sorted(Counter(len(hs[i])+len(hs[j]) for i,j in seq).items())
rem = [(i,j) for i,j in pairs if data[i][-1] is None or data[j][-1] is None]
print("Fragments (order, passes) -> count:",
      sorted(Counter((len(h),d[-1] is not None) for h,d in zip(hs,data)).items()))
print("Excluded pairs by order:",byorder(pairs))
print("All pairs / sufficient for all 24 / remaining:",len(pairs),len(pairs)-len(rem),len(rem))
print("Remaining by order:",byorder(rem),flush=True)

def assembled(i,j,perm,wl,wr,relabel):
    h,k = hs[i],hs[j]
    g,cut = glue(h,k,perm)
    n = len(h)
    col = {e:wl[e] for e in edges(h)}
    col.update({(n+u,n+v):relabel[wr[u,v]] for u,v in edges(k)})
    for t,(u,v) in enumerate(cut):
        q = perm[t]
        col[u,v] = wl[u,n+t]
        assert col[u,v]==relabel[wr[v-n,len(k)+q]]
    verify(g,col)
    return g,"".join(str(col[e]) for e in edges(g))

simple = [(i,j) for i,j in pairs if data[i][-1] is not None and data[j][-1] is not None]
if simple:
    i,j = max(simple,key=lambda ij: (sum(len(hs[t]) for t in ij)<=70,sum(len(hs[t]) for t in ij)))
    perm = (2,0,3,1)
    g,digits = assembled(i,j,perm,data[i][-1],data[j][-1],(0,1,4,5,2,3))
    print("Explicit positive example (left/right fragment graph6, perm on sorted degree-2 ports, digits):",
          serial(hs[i]),serial(hs[j]),perm,digits,flush=True)

def exact_pair(i,j):
    # Existentially join the two realizable signature sets. Neither palette is fixed.
    es,cn,D,A,_ = data[i]
    fs,cm,E,B,_ = data[j]
    off = 6*len(es)
    lift = lambda l: l+off if l>0 else l-off
    top = off+6*len(fs)
    sel = lambda t,u: top+4*t+u+1
    with Glucose4(bootstrap_with=cn) as s:
        for clause in cm:
            s.add_clause([lift(l) for l in clause])
        for t in range(4):
            for u in range(4):
                z = sel(t,u)
                for c in range(6):
                    a,b = 6*D[t]+c+1,off+6*E[u]+c+1
                    s.add_clause([-z,-a,b])
                    s.add_clause([-z,a,-b])
                for a in A[t]:
                    for b in B[u]:
                        for c in range(2,6):
                            s.add_clause([-z,-(6*a+c+1),-(off+6*b+c+1)])
        for perm in P:
            if not s.solve(assumptions=[sel(t,u) for t,u in enumerate(perm)]):
                g,_ = glue(hs[i],hs[j],perm)
                _,full = encode(g)
                with Glucose4(bootstrap_with=full,with_proof=True) as f:
                    assert not f.solve()
                    proof = f.get_proof()
                print("Full-graph UNSAT candidate, graph6 / perm / CNF clauses / proof lines:",
                      serial(g),perm,len(full),len(proof),flush=True)
                print("Proof (zlib/base85 JSON lines):",pack(proof),flush=True)
                return False
            pos = {l for l in s.get_model() if l>0}
            wl,wr = decode(es,pos),decode(fs,pos,off)
            for t,u in enumerate(perm):
                assert wl[es[D[t]]]==wr[fs[E[u]]]
                assert not ({wl[es[a]] for a in A[t]} & {wr[fs[b]] for b in B[u]} & {2,3,4,5})
            assembled(i,j,perm,wl,wr,tuple(range(6)))
    return True

nexact = 0
for i,j in rem:
    if monotonic()-start>276 or not exact_pair(i,j):
        break
    nexact += 1
print("Positive bijections by sufficient condition / by exact join:",
      24*len(simple),24*nexact,"remaining pairs:",len(rem)-nexact,
      "elapsed",round(monotonic()-start,1))
```
