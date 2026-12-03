```python
import sys, pathlib, tempfile, time
work = pathlib.Path("/tmp/fiveport-8zkkp8lk")
sys.path.insert(0,str(work))
import fp
src = r'''
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from itertools import combinations,combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache

def skeletons(b):
    atlas=nx.graph_atlas_g()
    if b<8:
        bases=[g for g in atlas if len(g)==b and nx.is_connected(g) and max(dict(g.degree()).values())<=3]
    else:
        buckets=defaultdict(list)
        for g in atlas:
            if len(g)!=7 or not nx.is_connected(g) or max(dict(g.degree()).values())>3: continue
            for k in (1,2,3):
                for vs in combinations([v for v in g if g.degree(v)<3],k):
                    h=g.copy(); h.add_edges_from((7,v) for v in vs)
                    key=nx.weisfeiler_lehman_graph_hash(h)
                    if not any(nx.is_isomorphic(h,q) for q in buckets[key]): buckets[key].append(h)
        bases=[g for bucket in buckets.values() for g in bucket]
    for g in bases:
        edges=sorted({tuple(sorted(e)) for e in g.edges}|{(i,i) for i in g})
        idx={e:i for i,e in enumerate(edges)}
        maps=[tuple(idx[tuple(sorted((p[i],p[j])))] for i,j in edges)
              for p in GraphMatcher(g,g).isomorphisms_iter()]
        m=[int(i!=j) for i,j in edges]
        deficit=[3-g.degree(i) for i in range(b)]
        seen=set()
        def gen():
            v=next((k for k,d in enumerate(deficit) if d),None)
            if v is None:
                key=tuple(m)
                if key in seen: return
                seen.update(tuple(m[k] for k in p) for p in maps)
                active=[k for k,mm in enumerate(m) if mm]
                ai={k:i for i,k in enumerate(active)}
                autos={tuple(ai[p[k]] for k in active) for p in maps if all(m[p[k]]==m[k] for k in range(len(m)))}
                yield [(edges[k],m[k]) for k in active],sorted(autos)
                return
            for w in [v,*g[v]]:
                if w<v or deficit[w]<(2 if w==v else 1): continue
                k=idx[v,w]
                m[k]+=1; deficit[v]-=1; deficit[w]-=1
                yield from gen()
                deficit[w]+=1; deficit[v]+=1; m[k]-=1
        yield from gen()

@lru_cache(None)
def options(mult,loop):
    return tuple((sum(a),a) for a in combinations_with_replacement(range(2 if loop else 0,6),mult)
                 if sum(a)<=5 and (loop or a.count(0)<=1))

def census():
    yield (5,[(i,(i+1)%5) for i in range(5)],tuple(range(5)))
    for b in (2,4,6,8):
        for edges,autos in skeletons(b):
            opts=[options(m,u==v) for (u,v),m in edges]
            ntypes=len(opts)
            mins=[0]*(ntypes+1)
            for i in reversed(range(ntypes)):
                mins[i]=mins[i+1]+min((d for d,_ in opts[i]),default=6)
            seen=set()
            st=[]
            def rec(i,left):
                if left<mins[i]: return
                if i==ntypes:
                    if left: return
                    key=tuple(st)
                    if key in seen: return
                    seen.update(tuple(key[k] for k in p) for p in autos)
                    es=[]; w=b
                    for ((u,v),m),a in zip(edges,st):
                        for d in a:
                            path=[u,*range(w,w+d),v]; w+=d
                            es.extend(zip(path,path[1:]))
                    assert w==b+5 and all(u!=v for u,v in es) and len({tuple(sorted(e)) for e in es})==len(es)
                    yield (w,es,tuple(range(b,w)))
                    return
                for d,a in opts[i]:
                    if d>left: continue
                    st.append(a)
                    yield from rec(i+1,left-d)
                    st.pop()
            yield from rec(0,5)
'''
(work/"census.py").write_text(src)
from census import census
from collections import Counter
import pickle
start=time.monotonic()
specs=list(census())
counts=Counter(n for n,_,_ in specs)
print("five-port census",counts,"seconds",round(time.monotonic()-start,2),flush=True)
assert counts=={5:1,7:6,9:52,11:536,13:6374}
(work/"specs.bin").write_bytes(pickle.dumps(specs))
with (work/"specs.txt").open("w") as f:
    for n,e,p in specs:
        print(n,len(e),*p,*(v for edge in e for v in edge),file=f)
import networkx as nx
for k in fp.raw:
    n,e,p=fp.raw[k]
    ids=[i for i,(m,es,ps) in enumerate(specs) if m==n and nx.is_isomorphic(fp.graph(n,e),fp.graph(m,es))]
    print(k,"census ids (zero-based)",ids)
```
