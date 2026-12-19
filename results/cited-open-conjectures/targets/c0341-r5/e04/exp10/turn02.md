```python
# Reduce the six-odd-face search to a finite set of coloring targets.
# The odd-girth folding lemma identifies two distance-two vertices of a
# non-9 face when the odd girth is 9. If it is >9 any such fold is safe.
# The fold cuts off a digon, preserving the parity of the shortened face.
# Deleting parallel edges and passing to a block cannot increase the number
# of odd faces. Thus a smallest obstruction has <=6 faces, all of length 9.
# Suppress degree-two vertices and split higher degrees by length-zero edges.
# For F=4,6 this gives a bridgeless cubic plane multigraph on 2F-4 vertices.
import itertools as I
from collections import Counter
import networkx as nx
import json

def add_unique(dst, g):
    if not any(nx.is_isomorphic(g,h) for h in dst):
        dst.append(g)

def simple_cubics(n):
    g=nx.MultiGraph()
    g.add_nodes_from(range(n))
    g.add_edges_from((0,j) for j in (1,2,3))
    def fill(i):
        if i==n:
            if nx.is_connected(g) and not list(nx.bridges(g)):
                yield g.copy()
            return
        need=3-g.degree(i)
        opts=[j for j in range(i+1,n) if g.degree(j)<3]
        for js in I.combinations(opts,need):
            g.add_edges_from((i,j) for j in js)
            yield from fill(i+1)
            g.remove_edges_from((i,j) for j in js)
    yield from fill(1)

def cubic_bank():
    base=nx.MultiGraph()
    base.add_edges_from([(0,1)]*3)
    bank={2:[base]}
    for n in (4,6,8):
        out=[]
        for g in simple_cubics(n):
            add_unique(out,g)
        # A nonsimple bridgeless cubic multigraph other than the theta graph
        # has a digon. Suppressing that digon gives a smaller such graph.
        for h in bank[n-2]:
            for u,v in set(tuple(sorted((u,v))) for u,v in h.edges()):
                g=h.copy()
                g.remove_edge(u,v)
                g.add_edges_from([(u,n-2),(n-2,n-1),(n-2,n-1),(n-1,v)])
                add_unique(out,g)
        bank[n]=out
    return bank

def maps(g):
    n=len(g)
    E=sorted(tuple(sorted(e)) for e in g.edges())
    m=len(E)
    D=[[] for _ in range(n)]
    for j,(u,v) in enumerate(E):
        D[u].append(2*j)
        D[v].append(2*j+1)
    groups={}
    for j,e in enumerate(E):
        groups.setdefault(e,[]).append(j)
    aut=[]
    for p in nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter():
        images=[groups[tuple(sorted((p[u],p[v])))] for u,v in groups]
        for choice in I.product(*(I.permutations(s) for s in images)):
            perm=[0]*m
            for src,dst in zip(groups.values(),choice):
                for i,j in zip(src,dst):
                    perm[i]=j
            aut.append(perm)
    seen=set()
    # Fix local orientation at one vertex; reversing every rotation is a mirror.
    for mask in range(1<<(n-1)):
        nxt=[0]*(2*m)
        for i,ds in enumerate(D):
            d=ds[::-1] if (mask<<1)>>i&1 else ds
            for v,w in zip(d,d[1:]+d[:1]):
                nxt[v^1]=w
        vis=set()
        faces=[]
        for d in range(2*m):
            if d not in vis:
                f=[]
                while d not in vis:
                    vis.add(d); f.append(d//2); d=nxt[d]
                faces.append(tuple(sorted(f)))
        if len(faces)!=2+m-n:
            continue
        key=tuple(sorted(faces))
        if key in seen:
            continue
        for perm in aut:
            seen.add(tuple(sorted(tuple(sorted(perm[j] for j in f)) for f in faces)))
        assert all(len(f)==len(set(f)) for f in faces)
        yield E,key

bank=cubic_bank()
print("abstract bridgeless cubic multigraph counts:",{n:len(v) for n,v in bank.items()})
targets=[]
for n in (4,8):
    counts=[]
    for g in bank[n]:
        mm=list(maps(g)); counts.append(len(mm)); targets.extend(mm)
    print("n =",n,"sphere map counts by abstract graph:",counts,"total",sum(counts))

# Count admissible 9-per-face lengths, including zeros for the split vertices.
# No cycle omission: odd primal cycles correspond to odd dual cuts. At degree
# 9 on every dual vertex only singleton and triple cuts need checking (F<=6).
def length_stats(E,faces):
    m=len(E); f=len(faces)
    dual=[tuple(i for i,s in enumerate(faces) if j in s) for j in range(m)]
    assert all(len(e)==2 for e in dual)
    # First aggregate parallel dual edges. Count their weak compositions later.
    pair=sorted(set(dual))
    mult=[dual.count(p) for p in pair]
    incident=[{j for j,p in enumerate(pair) if i in p} for i in range(f)]
    residual=[9]*f
    weight=[0]*len(pair)
    subsets=[s for s in I.combinations(range(f),3) if 0 in s] if f==6 else []
    triples=[[j for j,(u,v) in enumerate(pair) if u in s and v in s] for s in subsets]
    from math import comb
    out=[0,0,0,0]
    def finish(todo,number):
        if not todo:
            assert not any(residual)
            out[0]+=1; out[1]+=number
            # cut(S)=27-2*internal_weight(S) for |S|=3.
            if all(sum(weight[j] for j in js)<=9 for js in triples):
                out[2]+=1; out[3]+=number
            return
        v,js=min(((i,incident[i]&todo) for i in range(f) if incident[i]&todo),
                 key=lambda t:(len(t[1]),residual[t[0]]))
        js=sorted(js)
        rest=todo.difference(js)
        def alloc(pos,remaining,count):
            if pos==len(js):
                if remaining==0:
                    finish(rest,count)
                return
            j=js[pos]; a,b=pair[j]; u=a+b-v
            hi=min(remaining,residual[u])
            lo=remaining if pos+1==len(js) else 0
            for w in range(lo,hi+1):
                if not (incident[u]&rest) and residual[u]!=w:
                    continue
                residual[u]-=w; residual[v]-=w; weight[j]=w
                alloc(pos+1,remaining-w,count*comb(w+mult[j]-1,mult[j]-1))
                residual[v]+=w; residual[u]+=w
        alloc(0,residual[v],number)
    finish(set(range(len(pair))),1)
    return out

results=[]
for j,(E,faces) in enumerate(targets):
    s=length_stats(E,faces); results.append(s)
    print("map",j,"dual face sizes",sorted(map(len,faces)),
          "aggregate/all lengths, before/after odd cuts:",s,flush=True)
print("totals:",list(map(sum,zip(*results))))
# The printed counts do not rely on file persistence.
with open("six_face_icosahedral_targets.json","w") as out:
    json.dump(targets,out)
```
