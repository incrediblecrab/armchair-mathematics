```python
import os, sys, shutil, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="k5_fourport_"))
print("WORK", work, "C++", shutil.which("g++") or shutil.which("clang++"), flush=True)
src = r'''
import itertools as it
import json
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

def kernels(maxn):
    # A tuple lists edges with multiplicity; (a,a) is a loop.
    layer = [((0,1),)*3, ((0,0),(0,1),(1,1))]
    for n in range(2,maxn+1,2):
        yield n,layer
        if n == maxn: break
        buckets = defaultdict(list)
        newlayer = []
        def add(edges):
            edges = tuple(sorted(tuple(sorted(e)) for e in edges))
            G = nx.Graph()
            for (a,b),m in Counter(edges).items():
                G.add_edge(a,b,m=str(m))
            key = nx.weisfeiler_lehman_graph_hash(G,edge_attr="m")
            for H in buckets[key]:
                if nx.is_isomorphic(G,H,edge_match=lambda a,b:a["m"]==b["m"]):
                    return
            buckets[key].append(G)
            newlayer.append(edges)
        for E in layer:
            for i,(a,b) in enumerate(E):
                R = E[:i]+E[i+1:]
                # Subdivide, then attach a pendant loop.
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                # Subdivide this edge twice and add a parallel middle edge.
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d = E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+
                        ((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer = newlayer

def fragments(maxn):
    yield (4,[(0,1),(1,2),(2,3),(3,0)],[0,1,2,3])
    for n,layer in kernels(maxn-4):
        for E in layer:
            mult = Counter(E)
            B = sorted(mult)
            G = nx.Graph()
            for (a,b),m in mult.items(): G.add_edge(a,b,m=m)
            matcher = nx.algorithms.isomorphism.GraphMatcher(
                G,G,edge_match=lambda a,b:a["m"]==b["m"])
            perms = {tuple(B.index(tuple(sorted((p[a],p[b])))) for a,b in B)
                     for p in matcher.isomorphisms_iter()}
            seen = set()
            for sub in it.combinations_with_replacement(range(len(E)),4):
                z = [0]*len(E)
                for i in sub: z[i]+=1
                groups = defaultdict(list)
                for e,k in zip(E,z): groups[e].append(k)
                key = tuple(tuple(sorted(groups[e])) for e in B)
                if key in seen: continue
                if any((a==b and min(L)<2) or L.count(0)>1
                       for (a,b),L in zip(B,key)): continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges = []
                t = n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path = [a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:]))
                        t+=k
                assert t==n+4
                yield n+4,edges,list(range(n,n+4))

def save(folder,maxn):
    out = list(fragments(maxn))
    for n,E,T in out:
        G = nx.Graph(E)
        assert G.number_of_edges()==len(E) and nx.number_of_selfloops(G)==0
        assert nx.is_connected(G) and set(G)==set(range(n))
        assert all(G.degree(v)==3-(v in T) for v in G)
    Path(folder,"frags.json").write_text(json.dumps(out,separators=(",",":")))
    print("connected simple fragment counts by order",
          sorted(Counter(n for n,_,_ in out).items()),flush=True)
'''
(work/"gen.py").write_text(src)
sys.path.insert(0,str(work))
import gen
gen.save(work,12)
```
