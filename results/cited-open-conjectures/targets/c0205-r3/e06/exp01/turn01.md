```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="branch13_", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product, combinations
import networkx as nx

# A tree code records (side, degree excess over 3, high-both mark, children).
# Side 0 is a tail copy. Minimize over the one or two tree centers.
def encode(adj, labels, centers):
    def rec(v, p):
        return (*labels[v], tuple(sorted(rec(w,v) for w in adj[v] if w != p)))
    return min(rec(v,-1) for v in centers)

@lru_cache(None)
def trees(n):
    gs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    out = []
    for g in gs:
        adj = tuple(tuple(g[v]) for v in range(n))
        col = nx.bipartite.color(g)
        out.append((adj, tuple(col[v] for v in range(n)), tuple(nx.center(g))))
    return out

def weak(total, n):
    if n == 0:
        if total == 0: yield ()
    elif n == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in weak(total-i,n-1): yield (i,)+rest

@lru_cache(None)
def options(R,C,E,F,t):
    buckets = defaultdict(set)
    for n in range(1,10):  # each vertex has excess >=1, component sum <=9
        for adj, col, centers in trees(n):
            for flip in range(2):
                side = [c^flip for c in col]
                I,J = ([v for v in range(n) if side[v]==i] for i in range(2))
                r,s = len(I),len(J)
                if r>R or s>C: continue
                for e in range(min(E,9-n)+1):
                    for f in range(min(F,9-n-e)+1):
                        for u,v in product(weak(e,r),weak(f,s)):
                            d = [1]*n
                            for i,x in zip(I+J,u+v): d[i]+=x
                            if any(len(adj[i])>3+d[i] for i in range(n)): continue
                            for p,z in product([-1]+(I if t else []),[-1]+(J if t else [])):
                                if p>=0 and z in adj[p]: continue # physical loop
                                lab = [(side[i],d[i],int(i==p or i==z)) for i in range(n)]
                                key = r,s,e,f,int(p>=0),int(z>=0)
                                buckets[key].add(encode(adj,lab,centers))
    return {k:tuple(sorted(v)) for k,v in buckets.items()}

def forests(a,b,t,q,c):
    R,C=b+t,a+t
    m=3*(a+b)+R+C-c-q
    d=m-39
    target=(R,C,d-R,d-C,t,t)
    if min(target)<0: return
    opts=options(R,C,d-R,d-C,t)
    keys=sorted(opts)
    def join(rem,n,lo,previous):
        if n==1:
            if rem<lo: return
            for tree in opts.get(rem,()):
                if rem!=lo or tree>=previous: yield (tree,)
            return
        for k in keys:
            if k<lo or any(x>y for x,y in zip(k,rem)): continue
            left=tuple(y-x for x,y in zip(k,rem))
            if left[0]+left[1]<n-1 or left[0]+left[1]>9*(n-1): continue
            for tree in opts[k]:
                if k==lo and tree<previous: continue
                for rest in join(left,n-1,k,tree): yield (tree,)+rest
    yield from join(target,c,(),())

def unpack(forest):
    adj=[]; side=[]; delta=[]; mark=[]; comps=[]
    def visit(tr,parent):
        i=len(adj)
        s,d,z,ch=tr
        adj.append([]); side.append(s); delta.append(d); mark.append(z)
        if parent>=0: adj[i].append(parent);adj[parent].append(i)
        for sub in ch: visit(sub,i)
    for tr in forest:
        start=len(adj);visit(tr,-1);comps.append(tuple(range(start,len(adj))))
    return adj,side,delta,mark,comps

def leafscreen(forest):
    adj,side,d,z,comps=unpack(forest)
    isolated={side[i] for i,L in enumerate(adj) if not L}
    # At a tight leaf x every other member of the near shore and both
    # separator vertices are low on the opposite side. If delta=1 the
    # other shore member can have degree at most 3 on x's side, impossible.
    # For t=0, larger tight leaves need an isolated same-side copy there:
    # its heavy neighbors cannot lie in the opposite shore or in shore+S.
    lb=[int(len(L)==1 and (d[i]==1 or (not any(z) and side[i] not in isolated)))
        for i,L in enumerate(adj)]
    ok=all(sum(d[i]+lb[i] for i in T)<=9 for T in comps)
    return ok,lb

def profiles():
    for a,b,t in ((5,8,0),(6,7,0),(6,6,1)):
        for c in range(2,14+t):
            h=13+t-c
            for q in range(3-t,min(a,b)+1):
                m=3*(a+b)+h-q
                if m<52-min(a,b) or 2*(m-39)>9*c: continue
                yield a,b,t,q,c
'''
(work/"branch.py").write_text(src)
sys.path.insert(0,str(work))
from branch import *
import pickle
survivors={}
for p in profiles():
    a,b,t,q,c=p
    kept=[]; total=0
    for forest in forests(*p):
        total+=1
        if leafscreen(forest)[0]: kept.append(forest)
    survivors[p]=kept
    print("a b t q components",p,"h",13+t-c,"m",3*(a+b)+13+t-c-q,
          "component-screen orbits",total,"leaf-rejected",total-len(kept),
          "remaining",len(kept),flush=True)
with (work/"forests.pkl").open("wb") as f: pickle.dump(survivors,f)
```
