```python
from pathlib import Path
from tempfile import mkdtemp
out = Path(mkdtemp(prefix="fourcut-closure-"))
print("Work directory:", out, "previous results accessible:",
      Path("/tmp/fourcut-8u6qegcd/sat.jsonl").is_file(), flush=True)

source = r'''
import networkx as nx
import numpy as np
from itertools import combinations, permutations
from collections import Counter, defaultdict
from pysat.solvers import Glucose4
from hashlib import sha256
import json

def graph(s):
    return nx.from_graph6_bytes(s.encode())

def code(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

def edges(g):
    return sorted(tuple(sorted(e)) for e in g.edges())

def invariant(g):
    a=nx.to_numpy_array(g,nodelist=range(len(g)),dtype=np.int64)
    w=a
    cols=[]
    for _ in range(9):
        z=w@a
        cols.extend(((w*w).sum(1),(w*z).sum(1)))
        w=z
    rows=[r.tobytes() for r in np.column_stack(cols)]
    nx.set_node_attributes(g,dict(enumerate(rows)),"sig")
    return sha256(b"".join(sorted(rows))).digest()

class Registry:
    def __init__(self):
        self.items=[]
        self.buckets=defaultdict(list)
    def insert(self,g):
        bucket=self.buckets[invariant(g)]
        for idx in bucket:
            h=self.items[idx]
            if hasattr(nx,"vf2pp_is_isomorphic"):
                same=nx.vf2pp_is_isomorphic(g,h,node_label="sig")
            else:
                same=nx.is_isomorphic(g,h,node_match=lambda a,b:a["sig"]==b["sig"])
            if same: return idx,False
        idx=len(self.items)
        bucket.append(idx)
        self.items.append(g)
        return idx,True

def cut_info(g):
    es=edges(g); ix={e:i for i,e in enumerate(es)}
    t=nx.bfs_tree(g,0).to_undirected()
    s=[0]*len(es)
    for k,(u,v) in enumerate(e for e in es if not t.has_edge(*e)):
        p=nx.shortest_path(t,u,v)
        for e in [(u,v)]+[tuple(sorted(e)) for e in zip(p,p[1:])]:
            s[ix[e]] |= 1<<k
    one=defaultdict(list); two=defaultdict(list)
    for i,x in enumerate(s): one[x].append(i)
    for i,j in combinations(range(len(es)),2): two[s[i]^s[j]].append((i,j))
    small=[(i,) for i in one[0]]+list(two[0])
    small.extend((i,j,k) for k,x in enumerate(s) for i,j in two.get(x,()) if j<k)
    four=((i,j,k,l) for pairs in two.values() for (i,j),(k,l) in combinations(pairs,2) if j<k)
    def parts(c):
        h=g.copy()
        h.remove_edges_from(es[i] for i in c)
        return [v for v in nx.connected_components(h) if h.subgraph(v).number_of_edges()>=len(v)]
    if any(len(parts(c))>=2 for c in small): return None
    ans=[]
    for c in four:
        p=parts(c)
        if len(p)==2:
            assert sum(map(len,p))==len(g)
            ans.append(p)
    return ans

def odd_hist(g):
    n=len(g); full=(1<<n)-1; mate=[-1]*n
    ns=[sorted(g[v]) for v in range(n)]
    masks=[sum(1<<u for u in row) for row in ns]
    def visit(rem):
        if not rem:
            r=full; odd=0
            while r:
                v=(r&-r).bit_length()-1; prev=-1; size=0
                while r>>v&1:
                    r ^= 1<<v; size+=1
                    prev,v=v,next(u for u in ns[v] if u!=prev and u!=mate[v])
                odd+=size%2
            yield odd
            return
        r=rem; best=4
        while r:
            bit=r&-r; r-=bit; v=bit.bit_length()-1
            q=masks[v]&rem; d=q.bit_count()
            if d==0: return
            if d<best:
                v0,q0,best=v,q,d
                if d==1: break
        while q0:
            b=q0&-q0; q0-=b; u=b.bit_length()-1
            mate[u]=v0; mate[v0]=u
            yield from visit(rem ^ b ^ (1<<v0))
    cnt=Counter()
    for x in visit(full):
        if x<4: return {}
        cnt[x]+=1
    return dict(sorted(cnt.items()))

def packing(g):
    es=edges(g); m=len(es); line=[set() for _ in es]
    at=[[] for _ in g]
    for i,(u,v) in enumerate(es):
        at[u].append(i); at[v].append(i)
    for row in at:
        for i,j in combinations(row,2):
            line[i].add(j); line[j].add(i)
    clauses=[]
    for i in range(m):
        xi=6*i+1
        clauses.append(list(range(xi,xi+6)))
        clauses.extend([-xi-c,-xi-d] for c,d in combinations(range(6),2))
        d1=line[i]
        near=d1.union(*(line[j] for j in d1))
        for j in sorted(near):
            if j>i:
                clauses.extend([-xi-c,-6*j-1-c] for c in range(0 if j in d1 else 2,6))
    with Glucose4(bootstrap_with=clauses,with_proof=True) as solver:
        if not solver.solve():
            (out/"unsat.edges").write_text(repr(es))
            (out/"unsat.cnf").write_text(f"p cnf {6*m} {len(clauses)}\n"+
                "".join(" ".join(map(str,c))+" 0\n" for c in clauses))
            (out/"unsat.drat").write_text("\n".join(solver.get_proof())+"\n")
            raise RuntimeError(f"Unverified UNSAT, artifacts in {out}, graph6={code(g)}, edges={es}")
        pos=set(solver.get_model())
    digits=[]
    for i in range(m):
        c,=[c for c in range(6) if 6*i+c+1 in pos]
        digits.append(c)
    for c in range(6):
        group=[e for e,d in zip(es,digits) if c==d]
        vs={v for e in group for v in e}
        assert len(vs)==2*len(group)
        if c>=2: assert g.subgraph(vs).number_of_edges()==len(group)
    return "".join(map(str,digits))

def fragment(g,vs):
    h=nx.Graph()
    ix={v:i for i,v in enumerate(sorted(vs))}
    h.add_nodes_from(range(len(ix)))
    h.add_edges_from((ix[u],ix[v]) for u,v in g.subgraph(vs).edges())
    return h

def joins(a,b):
    p=sorted(v for v,d in a.degree() if d==2)
    q=sorted(v+len(a) for v,d in b.degree() if d==2)
    assert len(p)==len(q)==4
    h=nx.disjoint_union(a,b)
    for perm in permutations(range(4)):
        g=h.copy()
        g.add_edges_from((p[k],q[perm[k]]) for k in range(4))
        assert set(dict(g.degree()).values())=={3}
        yield perm,g
'''
(out/"lib.py").write_text(source)
exec(source)

texts = """kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W
kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W
kgAQpY?GG??@?HA?????Q?@W?Ao?????C?O@C?????????Q???U???J????????@???_C???G?????????@G????U????Ao???@??????O?????@?A????_????@G?????O?????@??????AO?@????o?????@W
kgAQpW??G?_????H?Ao?U?G??A???H??C??H??A???G???QC??E???JO???????@A????????G????g??????G???????AO????J?????U????C???????_???C?G?G?????????O??????AO?????Ao?????@W
kgAQpY?A??_@?H?G?A??Q??W?Ao?????C_?????G??C_????@?????H???Ao???UC????????G??A?G???????G??????AO????J?????U???O????????_??O??G???G???????O??????AO?????Ao?????@W
khc?@GUAo??@_???_@G??@???AO?Ao?@W??????G?G?_??????????H???Ao???UO????????G??@?G???C?A????????AO????J?????U?@??????????_@????G??_??????@????????AO?????Ao?????@W
k`S?@GUAq??@_@???_??Q?@W?Ao?????E??????G??C_???G??????H???Ao???U?_???????G??A?G??????@???????AO????J?????U???O????????_??O??G???G???????O??????AO?????Ao?????@W""".splitlines()

high=Registry(); frags=Registry(); pool=Registry()
expanded=0; done=set(); rnd=0
for s in texts:
    g=graph(s)
    assert len(g)==44 and high.insert(g)[1]
with (out/"sat44.jsonl").open("x",buffering=1) as sat:
    while expanded<len(high.items):
        rnd+=1
        while expanded<len(high.items):
            g=high.items[expanded]; cuts=cut_info(g)
            assert cuts and min(odd_hist(g))==4
            for parts in cuts:
                for vs in parts: frags.insert(fragment(g,vs))
            expanded+=1
        batch=[(i,j) for i,a in enumerate(frags.items)
               for j in range(i,len(frags.items)) if len(a)+len(frags.items[j])==44 and (i,j) not in done]
        print("Round",rnd,"high",expanded,"fragment types",len(frags.items),"new order-44 pairs",len(batch),flush=True)
        for i,j in batch:
            done.add((i,j))
            for perm,g in joins(frags.items[i],frags.items[j]):
                if not pool.insert(g)[1]: continue
                digits=packing(g); s=code(g)
                sat.write(json.dumps([i,j,perm,s,digits])+"\n")
                hist=odd_hist(g)
                if hist and min(hist)==4 and cut_info(g) is not None and high.insert(g)[1]:
                    print("New oddness-four class",len(high.items),hist,s,digits,flush=True)
        print("Round result: order-44 distinct SAT",len(pool.items),"cumulative oddness-four",len(high.items),flush=True)
(out/"high.g6").write_text("\n".join(map(code,high.items))+"\n")
(out/"frags.g6").write_text("\n".join(map(code,frags.items))+"\n")
print("Closure order-44 totals: pairs",len(done),"raw",24*len(done),"SAT",len(pool.items),"high",len(high.items))
print("Fragment sizes",sorted(Counter(map(len,frags.items)).items()))
print("Eligible fragment pairs by total order",
      sorted(Counter(len(a)+len(b) for i,a in enumerate(frags.items) for b in frags.items[i:]
                     if len(a)+len(b)<=44).items()))
print("sat44.jsonl SHA256:",sha256((out/"sat44.jsonl").read_bytes()).hexdigest())
```
