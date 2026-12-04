```python
import itertools as I
import time, random
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool, WCNF
from pysat.card import CardEnc, EncType
from pysat.examples.rc2 import RC2

w=(0,1,2,0,3,4)
core=((0,1),(0,2),(0,3),(0,4),(1,2),(3,4))
c=(4,3,4,4,4,3)
B=sum(c)
n=B+5
g=nx.cycle_graph(B)
g.add_edges_from((B+a,B+b) for a,b in core)
s=0
for h,k in zip(w,c):
    g.add_edges_from((B+h,j%B) for j in range(s,s+k+1))
    s+=k
cone=g.copy()
cone.add_edges_from((i,n) for i in range(B))
assert nx.check_planarity(cone)[0] and cone.number_of_edges()==3*(n+1)-6
assert sum(nx.triangles(cone).values())==3*(2*(n+1)-4)
print("disk",n,"boundary",B,"core",core,"walk",w,"runs",c,flush=True)

pairs=list(I.combinations(range(n),2))
bits={e:1<<i for i,e in enumerate(pairs)}
T=[[(t,sum(bits[e] for e in I.combinations(t,2)))
    for t in I.combinations(sorted(g[v]),min(3,g.degree(v)))] for v in range(n)]
fixed=sum(0 for _ in ())
for row in T:
    if len(row)==1:
        fixed|=row[0][1]
junctions=[v for v in range(B) if len(T[v])>1]
hubs=list(range(B,n))
print("forced clique union",fixed.bit_count(),"edges; junctions",junctions,"choice counts",
      [len(T[v]) for v in junctions+hubs],flush=True)

def graph(mask):
    H=nx.empty_graph(n)
    while mask:
        u=mask&-mask
        H.add_edge(*pairs[u.bit_length()-1])
        mask^=u
    return H

def optimum():
    pool=IDPool()
    f=WCNF()
    X=lambda v,i:pool.id(('col',v,i))
    for v in range(n):
        f.append([X(v,i) for i in range(4)])
        for a,b in I.combinations(range(4),2):
            f.append([-X(v,a),-X(v,b)])
        for k in range(1,min(3,g.degree(v))+1):
            t=pool.id(('threshold',v,k))
            for subset in I.combinations(range(4),k-1):
                f.append([-t]+[X(u,i) for u in g[v] for i in range(4) if i not in subset])
            f.append([t],weight=1)
    with RC2(f) as s:
        m=set(s.compute())
        C=[next(i for i in range(4) if X(v,i) in m) for v in range(n)]
        seen=[len({C[u] for u in g[v]}) for v in range(n)]
        assert s.cost==sum(max(0,min(3,g.degree(v))-seen[v]) for v in range(n))
        return s.cost,''.join(map(str,C)),seen

print("unrestricted D*, map, open-neighborhood counts",optimum(),flush=True)
cutdb=[]
cache={}
checks=Counter()
def planar(mask):
    if mask in cache:
        return cache[mask]
    if any((z&mask)==z for z in reversed(cutdb)):
        checks['cut_hits']+=1
        return False
    H=graph(mask)
    ok=nx.check_planarity(H)[0]
    checks['LR_tests']+=1
    if not ok:
        checks['nonplanar_LR']+=1
        if checks['nonplanar_LR']<=12 or checks['nonplanar_LR']%35==0:
            K=nx.algorithms.planarity.get_counterexample(H)
            z=sum(bits[tuple(sorted(e))] for e in K.edges)
            assert z&mask==z
            cutdb.append(z)
    if len(cache)<240000:
        cache[mask]=ok
    return ok

def minimal_additions(mask,v):
    candidates={es&~mask for _,es in T[v]}
    if 0 in candidates:
        return [0]
    minimal=[]
    for a in sorted(candidates,key=lambda x:(x.bit_count(),x)):
        if not any((a&b)==b for b in minimal):
            minimal.append(a)
    return minimal

def record(mask):
    W=[next(t for t,es in row if es&mask==es) for row in T]
    H=nx.empty_graph(n)
    for v,t in enumerate(W):
        assert len(t)==min(3,g.degree(v)) and set(t)<=set(g[v])
        H.add_edges_from(I.combinations(t,2))
    ok,emb=nx.check_planarity(H)
    assert ok
    emb.check_structure()
    print("PLANAR certificate triples",W,"union edges",H.number_of_edges(),flush=True)
    X=lambda v,i:1+4*v+i
    clauses=[]
    for v in g:
        row=[X(v,i) for i in range(4)]
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in I.combinations(row,2))
    for x,y in H.edges:
        clauses.extend([-X(x,i),-X(y,i)] for i in range(4))
    with Solver(name='g4',bootstrap_with=clauses) as s:
        assert s.solve()
        m=set(s.get_model())
        C=[next(i for i in range(4) if X(v,i) in m) for v in range(n)]
        seen=[len({C[u] for u in g[v]}) for v in range(n)]
        assert min(seen)>=3
        print("proper on witness only:",''.join(map(str,C)),seen,flush=True)

def run():
    start=time.monotonic()
    stop=start+238
    masks={fixed}
    assert planar(fixed)
    for v in junctions:
        nxt={m|d for m in masks for d in minimal_additions(m,v) if planar(m|d)}
        print("junction",v,"distinct undominated-choice planar partial unions",len(nxt),flush=True)
        masks=nxt
    sizes=Counter()
    for m in masks:
        sizes[sum(any(es&m==es for _,es in T[v]) for v in hubs)]+=1
    print("additional hubs already satisfied distribution",dict(sizes),"cuts",len(cutdb),flush=True)
    visited=set()
    stats=Counter()
    def solve(m):
        if time.monotonic()>stop:
            raise TimeoutError
        if m in visited:
            return None
        visited.add(m)
        rows=[(minimal_additions(m,v),v) for v in hubs]
        rows=[(a,v) for a,v in rows if a!=[0]]
        if not rows:
            return m
        best=None
        for opts,v in sorted(rows,key=lambda a:len(a[0])):
            feasible=[]
            for d in opts:
                if planar(m|d):
                    feasible.append(d)
                    if best is not None and len(feasible)>=len(best):
                        break
            if not feasible:
                stats['no_planar_choice']+=1
                return None
            if best is None or len(feasible)<len(best):
                best=feasible
        for d in best:
            out=solve(m|d)
            if out is not None:
                return out
        return None
    ranked=sorted(masks,key=lambda m:(-sum(any(es&m==es for _,es in T[v]) for v in hubs),
                                      m.bit_count(),m))
    try:
        for i,m in enumerate(ranked):
            out=solve(m)
            if out is not None:
                record(out)
                print("boundary cases tried",i+1,flush=True)
                break
        else:
            print("EXHAUSTIVE: NO PLANAR WITNESS. Distinct full boundary cases eliminated:",len(ranked),flush=True)
    except TimeoutError:
        print("UNFINISHED boundary case",i,"of",len(ranked),flush=True)
    print("visited search states",len(visited),dict(stats),"planarity",dict(checks),
          "Kuratowski clauses",len(cutdb),"elapsed",round(time.monotonic()-start,1),flush=True)
run()
```
