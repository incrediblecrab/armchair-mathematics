```python
import itertools as it
import json
import shutil
import tempfile
import time
from pathlib import Path
import networkx as nx
import numpy as np

work = Path(tempfile.mkdtemp(prefix="threewire_"))
print("WORK", work, "compiler", shutil.which("g++"), flush=True)
src = r'''
import itertools as it
import networkx as nx
import numpy as np

def catalog():
    out, buckets = [], {}
    def add(name, g):
        if not nx.is_connected(g) or sorted(dict(g.degree()).values()).count(2) != 6:
            return
        assert all(d in (2,3) for _,d in g.degree())
        g = nx.convert_node_labels_to_integers(g, ordering="sorted")
        k = (len(g), nx.weisfeiler_lehman_graph_hash(g, iterations=4))
        for i in buckets.get(k, []):
            if nx.is_isomorphic(out[i][1], g):
                return
        buckets.setdefault(k, []).append(len(out))
        out.append((name,g))
    add("C6", nx.cycle_graph(6))
    for kname, n, edges in [
        ("theta",2,[(0,1)]*3),
        ("dumbbell",2,[(0,0),(0,1),(1,1)]),
        ("K4",4,list(it.combinations(range(4),2)))
    ]:
        for bars in it.combinations(range(6+len(edges)-1),len(edges)-1):
            cuts = (-1,)+bars+(6+len(edges)-1,)
            ds = [b-a-1 for a,b in zip(cuts,cuts[1:])]
            g = nx.Graph()
            g.add_nodes_from(range(n))
            t = n
            for (u,v),d in zip(edges,ds):
                nx.add_path(g,[u]+list(range(t,t+d))+[v])
                t += d
            if nx.number_of_selfloops(g) or max(dict(g.degree()).values()) != 3:
                continue
            if any(g.degree(i)!=3 for i in range(n)):
                continue
            add(kname+":"+str(ds),g)
    h = nx.Graph([(0,1)])
    for u,v,w in [(0,2,4),(0,3,5),(1,2,6),(1,3,7),(2,3,8)]:
        nx.add_path(h,[u,w,v])
    nx.add_cycle(h,range(9,14))
    h.add_edges_from((i,i+5) for i in range(4,9))
    b = nx.Graph()
    for cyc in [(0,1,2),(5,8,9),(3,6,4,7)]:
        nx.add_cycle(b,cyc)
    b.add_edges_from([(0,3),(1,4),(2,5),(6,8),(7,9)])
    for tag,parent in [("H",h),("TS",b)]:
        assert all(d==3 for _,d in parent.degree())
        for u,v in it.combinations(sorted(parent),2):
            if nx.shortest_path_length(parent,u,v)>=3:
                g=parent.copy()
                g.remove_nodes_from([u,v])
                add(f"{tag}-v{u},{v}",g)
    for cut in it.combinations(range(4,9),3):
        g=h.copy()
        g.remove_edges_from((i,i+5) for i in cut)
        add("H-open:"+str(cut),g)
    return out

edges4=list(it.permutations(range(4),2))
def digit(a,b):
    return edges4.index((a,b))
def perm_digits(p):
    return [digit(p[a],p[b]) for a,b in edges4]
norm=[]
for a,b in edges4:
    p=[(a,b,*sorted(set(range(4))-{a,b})).index(i) for i in range(4)]
    norm.append(perm_digits(p))
norm=np.asarray(norm,dtype=np.int32)
swap=np.asarray(perm_digits([0,1,3,2]),dtype=np.int32)
choices=np.asarray(list(it.product(range(2),repeat=6)),dtype=np.int32)
powers=12**np.arange(4,-1,-1,dtype=np.int32)

def four(g):
    n=len(g)
    N=[tuple(sorted(g[v])) for v in range(n)]
    ports=[v for v in range(n) if len(N[v])==2]
    triples=[set(a) for a in N if len(a)==3]
    order=[]
    left=set(range(n))
    while left:
        def score(v):
            known=set(order)
            return (sum(v in t and t-{v}<=known for t in triples),
                    len(known.intersection(N[v])),
                    sum(len(t & known) for t in triples if v in t),
                    len(N[v]),-v)
        v=max(left,key=score)
        order.append(v); left.remove(v)
    before=[]; test=[]; seen=set()
    for v in order:
        before.append(tuple(seen.intersection(N[v])))
        seen.add(v)
        test.append([tuple(t-{v}) for t in triples if v in t and t<=seen])
    c=[-1]*n
    sig=set()
    def dfs(i,k):
        if i==n:
            s=[]
            for v in ports:
                a,b=(c[w] for w in N[v])
                opts=sorted((a,b) if a!=b else set(range(4))-{c[v],a})
                assert len(opts)==2 and c[v] not in opts
                s.append(12*digit(c[v],opts[0])+digit(c[v],opts[1]))
            sig.add(tuple(s))
            return
        v=order[i]
        for x in range(min(4,k+1)):
            if any(c[w]==x for w in before[i]):
                continue
            if any((c[a]==c[b]==x) or (c[a]!=c[b] and x not in (c[a],c[b]))
                   for a,b in test[i]):
                continue
            c[v]=x
            dfs(i+1,max(k,x+1))
        c[v]=-1
    dfs(0,0)
    # Store every labelled boundary row with first port fixed to (0,1).
    # All other first ports are obtained by a palette permutation.
    tab=np.zeros(12**5,dtype=np.bool_)
    siglist=list(sig)
    for pos in range(0,len(siglist),256):
        s=np.array(siglist[pos:pos+256],dtype=np.int32)
        d=np.where(choices[None,:,:],(s%12)[:,None,:],(s//12)[:,None,:])
        t=norm[d[:,:,0,None],d][:,:,1:]
        tab[t@powers]=True
        tab[swap[t]@powers]=True
    return tab,len(sig)
'''
(work/"lib.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import lib
t0=time.monotonic()
cat=lib.catalog()
print("unordered connected tiles",len(cat),flush=True)
rows=[]
tabs={}
for i,(name,g) in enumerate(cat):
    tab,ns=lib.four(g)
    tabs[str(i)]=np.packbits(tab,bitorder="little")
    rows.append(dict(name=name,n=len(g),edges=sorted([sorted(e) for e in g.edges()]),
                     ports=sorted(v for v,d in g.degree() if d==2),
                     signatures=ns,labelled_four_rows=12*int(tab.sum())))
(work/"catalog.json").write_text(json.dumps(rows))
np.savez_compressed(work/"four.npz",**tabs)
print("order counts",{n:sum(r["n"]==n for r in rows) for n in sorted({r["n"] for r in rows})})
print("sparsest actual four-tables: id, order, labelled rows / 12^6, recipe")
for i in sorted(range(len(rows)),key=lambda i:rows[i]["labelled_four_rows"])[:20]:
    r=rows[i]
    print(i,r["n"],r["labelled_four_rows"],r["name"])
print("elapsed",round(time.monotonic()-t0,2),flush=True)
```
