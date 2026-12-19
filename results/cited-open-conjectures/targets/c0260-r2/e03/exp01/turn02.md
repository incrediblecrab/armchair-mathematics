```python
from pathlib import Path
import sys
work = Path("/tmp/fourcut-x2bgqies")
sys.path.insert(0,str(work))
src = r'''
from fourcut import *
from operator import eq
from pathlib import Path
from time import monotonic
import json

def serial(g):
    h = nx.Graph()
    h.add_nodes_from(range(len(g)))
    h.add_edges_from(edges(g))
    return nx.to_graph6_bytes(h,header=False).decode().strip()

def census_member(g):
    # Filter parents only to recover the fragment inventory, not to retest their colorability.
    n = len(g)
    adj = [sum(1<<v for v in g[u]) for u in range(n)]
    for u,v in combinations(range(n),2):
        k = (adj[u]&adj[v]).bit_count()
        if k>=2 or (k and (adj[u]>>v)&1):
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
                    options = adj[u] ^ (1<<mate[u])
                    if prev>=0:
                        options ^= 1<<prev
                    v = (options&-options).bit_length()-1
                    prev,u = u,v
                    if u==a:
                        break
                odd += size%2
            best = min(best,odd)
            return best<=2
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
    # In a connected cubic graph, after excluding 1- and 2-edge cuts,
    # every 3-edge cut except the star of a vertex has cycles on both sides.
    es = edges(g)
    col = dict.fromkeys(es,0)
    for k,cy in enumerate(nx.cycle_basis(g)):
        for u,v in zip(cy,cy[1:]+cy[:1]):
            col[edge(u,v)] |= 1<<k
    by = {v:e for e,v in col.items()}
    if 0 in by or len(by)!=len(es):
        return False
    for a,b in combinations(es,2):
        c = by.get(col[a]^col[b])
        if c is not None and not (set(a)&set(b)&set(c)):
            return False
    return True

def key_parent(g):
    for u in g:
        dist = Counter(nx.single_source_shortest_path_length(g,u).values())
        g.nodes[u]["profile"] = tuple(dist[i] for i in range(len(dist)))
    return tuple(sorted(g.nodes[u]["profile"] for u in g))

def port_aut(h):
    p = sorted(v for v,d in h.degree if d==2)
    assert len(p)==4
    return {tuple(p.index(f[u]) for u in p)
            for f in nx.isomorphism.GraphMatcher(h,h).isomorphisms_iter()}

def recover(seconds=210):
    wd = Path(__file__).parent
    t = monotonic()
    parents = list(seeds.values())
    checkpoint = wd/"parent-pool.json"
    if checkpoint.exists():
        parents = json.loads(checkpoint.read_text())
    par_buckets = defaultdict(list)
    hs,autos,buckets = [],[],defaultdict(list)
    def absorb(g):
        for cut,parts in cuts(g):
            assert len({v for e in cut for v in e})==8
            for part in parts:
                vs = sorted(part)
                h = nx.relabel_nodes(g.subgraph(vs),dict(zip(vs,range(len(vs)))),copy=True)
                fp = (len(h),nx.weisfeiler_lehman_graph_hash(h,iterations=8))
                if not any(nx.is_isomorphic(h,hs[i]) for i in buckets[fp]):
                    buckets[fp].append(len(hs))
                    hs.append(h)
                    autos.append(port_aut(h))
    for txt in parents:
        g = nx.from_graph6_bytes(txt.encode())
        par_buckets[key_parent(g)].append(g)
        absorb(g)
    checked = set()
    tested = 0
    while len(parents)<31 and monotonic()-t<seconds:
        todo = [(i,j) for i,j in combinations_with_replacement(range(len(hs)),2)
                if len(hs[i])+len(hs[j])==44 and (i,j) not in checked]
        if not todo:
            break
        for i,j in todo:
            checked.add((i,j))
            seen = set()
            for perm in permutations(range(4)):
                if perm in seen:
                    continue
                seen.update(tuple(b[perm[a[k]]] for k in range(4))
                            for a in autos[i] for b in autos[j])
                g,_ = glue(hs[i],hs[j],perm)
                tested += 1
                if not census_member(g):
                    continue
                fp = key_parent(g)
                if any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["profile"]==b["profile"])
                       for h in par_buckets[fp]):
                    continue
                par_buckets[fp].append(g)
                parents.append(serial(g))
                checkpoint.write_text(json.dumps(parents))
                absorb(g)
            if len(parents)>=31 or monotonic()-t>=seconds:
                break
    print("Inventory recovery: parents, fragment types, parent joins examined, seconds:",
          len(parents),len(hs),tested,round(monotonic()-t,1),flush=True)
    (wd/"fragment-pool.json").write_text(json.dumps([serial(h) for h in hs]))
    return hs

def screen(hs):
    ws = [sufficient(h) for h in hs]
    tally = Counter((len(h),w is not None) for h,w in zip(hs,ws))
    print("Fragment counts (order, passes two-strong boundary restriction):",sorted(tally.items()))
    pairs = [(i,j) for i,j in combinations_with_replacement(range(len(hs)),2)
             if len(hs[i])+len(hs[j])>44]
    rem = [(i,j) for i,j in pairs if ws[i] is None or ws[j] is None]
    print("Excluded pairs / certified for every bijection / unresolved:",
          len(pairs),len(pairs)-len(rem),len(rem))
    print("Unresolved by glued order:",sorted(Counter(len(hs[i])+len(hs[j]) for i,j in rem).items()))
    print("Orders of all previously excluded pairs:",
          sorted(Counter(len(hs[i])+len(hs[j]) for i,j in pairs).items()))
    print("Failed fragment indices:",[i for i,w in enumerate(ws) if w is None])
'''
(work/"inventory.py").write_text(src)
from inventory import recover, screen
hs = recover()
screen(hs)
```
