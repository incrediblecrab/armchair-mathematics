```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4

base = """kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W
kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W
kgAQpY?GG??@?HA?????Q?@W?Ao?????C?O@C?????????Q???U???J????????@???_C???G?????????@G????U????Ao???@??????O?????@?A????_????@G?????O?????@??????AO?@????o?????@W
kgAQpW??G?_????H?Ao?U?G??A???H??C??H??A???G???QC??E???JO???????@A????????G????g??????G???????AO????J?????U????C???????_???C?G?G?????????O??????AO?????Ao?????@W
kgAQpY?A??_@?H?G?A??Q??W?Ao?????C_?????G??C_????@?????H???Ao???UC????????G??A?G???????G??????AO????J?????U???O????????_??O??G???G???????O??????AO?????Ao?????@W
khc?@GUAo??@_???_@G??@???AO?Ao?@W??????G?G?_??????????H???Ao???UO????????G??@?G???C?A????????AO????J?????U?@??????????_@????G??_??????@????????AO?????Ao?????@W
k`S?@GUAq??@_@???_??Q?@W?Ao?????E??????G??C_???G??????H???Ao???U?_???????G??A?G??????@???????AO????J?????U???O????????_??O??G???G???????O??????AO?????Ao?????@W""".splitlines()
seed = [nx.from_graph6_bytes(s.encode()) for s in base]
for p,u,v,x,y in [(0,0,10,18,19),(1,2,28,36,37),(1,2,28,39,42),
                   (2,4,6,18,28),(2,8,9,18,28),(2,18,28,36,37),
                   (3,4,28,27,26),(3,4,28,42,39),(4,2,20,11,10),
                   (4,2,20,16,13),(5,0,1,30,20),(5,5,8,30,20),
                   (6,0,1,2,24),(6,2,24,13,16)]:
    g=seed[p].copy()
    g.remove_edge(u,v); g.remove_edge(x,y); g.add_edges_from([(u,x),(v,y)])
    seed.append(g)

def g6(g):
    return nx.to_graph6_bytes(g,header=False).strip().decode()
def edges(g):
    return sorted(tuple(sorted(e)) for e in g.edges())
def sig(g):
    a=nx.to_numpy_array(g,nodelist=range(len(g)),dtype=np.int64)
    w=a; cols=[]
    for _ in range(9):
        z=w@a
        cols.extend(((w*w).sum(1),(w*z).sum(1)))
        w=z
    rows=[r.tobytes() for r in np.column_stack(cols)]
    nx.set_node_attributes(g,dict(enumerate(rows)),"sig")
    return sha256(b"".join(sorted(rows))).digest()
class Registry:
    def __init__(self):
        self.items=[]; self.buckets=defaultdict(list)
    def insert(self,g):
        bucket=self.buckets[sig(g)]
        for idx in bucket:
            h=self.items[idx]
            if hasattr(nx,"vf2pp_is_isomorphic"):
                same=nx.vf2pp_is_isomorphic(g,h,node_label="sig")
            else:
                same=nx.is_isomorphic(g,h,node_match=lambda a,b:a["sig"]==b["sig"])
            if same: return idx,False
        idx=len(self.items); bucket.append(idx); self.items.append(g)
        return idx,True

def cyclic_cuts(g):
    es=edges(g); ix={e:i for i,e in enumerate(es)}
    t=nx.bfs_tree(g,0).to_undirected()
    s=[0]*len(es)
    for k,(u,v) in enumerate(e for e in es if not t.has_edge(*e)):
        p=nx.shortest_path(t,u,v)
        for e in [(u,v)]+[tuple(sorted(e)) for e in zip(p,p[1:])]:
            s[ix[e]] |= 1<<k
    # In a cubic graph a tree shore of a bond of size <=3 is a singleton.
    if 0 in s or len(set(s))!=len(s): return None
    one={x:i for i,x in enumerate(s)}; two=defaultdict(list)
    for i,j in combinations(range(len(es)),2):
        x=s[i]^s[j]; two[x].append((i,j))
        k=one.get(x,-1)
        if k>j and not(set(es[i])&set(es[j])&set(es[k])): return None
    result=[]
    for pairs in two.values():
        for (i,j),(k,l) in combinations(pairs,2):
            if j>=k: continue
            h=g.copy(); h.remove_edges_from(es[z] for z in (i,j,k,l))
            parts=list(nx.connected_components(h))
            if len(parts)==2 and all(h.subgraph(vs).number_of_edges()>=len(vs) for vs in parts):
                result.append(parts)
    return result

def odd_four(g):
    n=len(g); full=(1<<n)-1
    ns=[list(g[v]) for v in range(n)]
    masks=[sum(1<<u for u in row) for row in ns]; mate=[-1]*n
    hist=Counter()
    def visit(r):
        if not r:
            todo=full; odd=0
            while todo:
                v=(todo&-todo).bit_length()-1; prev=-1; size=0
                while todo>>v&1:
                    todo ^= 1<<v; size+=1
                    prev,v=v,next(u for u in ns[v] if u!=prev and u!=mate[v])
                odd+=size%2
            if odd<4: return False
            hist[odd]+=1; return True
        t=r; best=4
        while t:
            b=t&-t; t-=b; v=b.bit_length()-1; o=masks[v]&r; k=o.bit_count()
            if k==0: return True
            if k<best:
                v0,q,best=v,o,k
                if k==1: break
        while q:
            b=q&-q; q-=b; u=b.bit_length()-1
            mate[u]=v0; mate[v0]=u
            if not visit(r^b^(1<<v0)): return False
        return True
    return dict(sorted(hist.items())) if visit(full) and hist[4] else None

def packing(g):
    es=edges(g); m=len(es); line=[set() for _ in es]; at=[[] for _ in g]
    for i,(u,v) in enumerate(es):
        at[u].append(i); at[v].append(i)
    for row in at:
        for i,j in combinations(row,2):
            line[i].add(j); line[j].add(i)
    clauses=[]
    for i in range(m):
        v=6*i+1
        clauses.append(list(range(v,v+6)))
        clauses.extend([-v-c,-v-d] for c,d in combinations(range(6),2))
        d1=line[i]
        for j in sorted(d1.union(*(line[k] for k in d1))):
            if j>i:
                clauses.extend([-v-c,-6*j-1-c] for c in range(0 if j in d1 else 2,6))
    with Glucose4(bootstrap_with=clauses,with_proof=True) as sol:
        if not sol.solve():
            out=Path(mkdtemp(prefix="fourcut-candidate-"))
            (out/"g.edges").write_text(repr(es))
            (out/"g.cnf").write_text(f"p cnf {6*m} {len(clauses)}\n"+
                "".join(" ".join(map(str,c))+" 0\n" for c in clauses))
            (out/"g.drat").write_text("\n".join(sol.get_proof())+"\n")
            raise RuntimeError(f"Unverified UNSAT: {g6(g)}, edges={es}, artifacts={out}")
        pos=set(sol.get_model())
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

high=Registry(); frags=Registry(); pool=Registry()
for g in seed: assert high.insert(g)[1]
def port_data(h):
    p=sorted(v for v,d in h.degree() if d==2)
    assert len(p)==4 and all(d in (2,3) for _,d in h.degree())
    match=nx.algorithms.isomorphism.GraphMatcher(h,h,node_match=lambda a,b:a["sig"]==b["sig"])
    group={tuple(p.index(f[v]) for v in p) for f in match.isomorphisms_iter()}
    return p,group

perms=set(permutations(range(4)))
def orbits(a,b,equal):
    unseen=perms.copy()
    while unseen:
        p=min(unseen)
        orb={tuple(t[p[s[k]]] for k in range(4)) for s in a for t in b}
        if equal: orb|={tuple(q.index(k) for k in range(4)) for q in orb}
        assert orb<=unseen
        yield p,len(orb)
        unseen-=orb

expanded=0; done=set(); data=[]; raw=Counter(); orbreps=Counter(); counts=Counter()
certs={}; cutnums=[]; sha=sha256()
while expanded<len(high.items):
    while expanded<len(high.items):
        g=high.items[expanded]; cuts=cyclic_cuts(g)
        assert cuts and odd_four(g)
        cutnums.append(len(cuts))
        for parts in cuts:
            for vs in parts:
                h=nx.convert_node_labels_to_integers(g.subgraph(vs),ordering="sorted")
                idx,new=frags.insert(h)
                if new: data.append(port_data(h))
        expanded+=1
    batch=[(i,j) for i,a in enumerate(frags.items) for j in range(i,len(frags.items))
           if len(a)+len(frags.items[j])<=44 and (i,j) not in done]
    print("Round:",expanded,"sources;",len(frags.items),"fragment types;",len(batch),"new pairs",flush=True)
    for i,j in batch:
        done.add((i,j)); a,b=frags.items[i],frags.items[j]
        p,ga=data[i]; q,gb=data[j]; n=len(a)+len(b)
        # disjoint_union renumbers by iteration order; integer labels need not
        # have been inserted in numerical order by a NetworkX subgraph.
        h=nx.Graph()
        h.add_nodes_from(range(n)); h.add_edges_from(a.edges())
        h.add_edges_from((len(a)+u,len(a)+v) for u,v in b.edges())
        total=0
        for perm,mult in orbits(ga,gb,i==j):
            total+=mult; raw[n]+=mult; orbreps[n]+=1
            g=h.copy(); g.add_edges_from((p[k],len(a)+q[perm[k]]) for k in range(4))
            assert all(d==3 for _,d in g.degree()) and nx.is_connected(g)
            idx,new=pool.insert(g)
            if not new: continue
            digits=packing(g); counts[n]+=1
            s=g6(g); sha.update((s+" "+digits+"\n").encode())
            if n==44:
                hist=odd_four(g)
                if hist and cyclic_cuts(g) is not None:
                    hid,isnew=high.insert(g); certs[hid]=(s,digits)
                    if isnew: print("NEW SOURCE",hid,hist,s,digits,flush=True)
        assert total==24
assert set(certs)==set(range(len(high.items)))
print("Source cut counts",cutnums,"sum",sum(cutnums))
print("Source classes",len(high.items),"fragment types by size",sorted(Counter(map(len,frags.items)).items()))
print("Eligible pairs",len(done),"raw pairings",sum(raw.values()),"boundary-orbit reps",sum(orbreps.values()))
print("Order: raw, orbit reps, distinct verified SAT",
      [(n,raw[n],orbreps[n],counts[n]) for n in sorted(raw)])
print("Total distinct verified SAT",sum(counts.values()),"SAT transcript digest",sha.hexdigest())
```
