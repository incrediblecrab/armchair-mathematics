```python
import itertools as I, time
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

start = time.monotonic()
P = nx.petersen_graph()
perm = list(I.permutations(range(4)))
def norm(g):
    vs = sorted(g)
    h = nx.Graph()
    h.add_nodes_from(range(len(vs)))
    lab = {v:i for i,v in enumerate(vs)}
    h.add_edges_from((lab[u],lab[v]) for u,v in g.edges())
    return h
def minus(g,vs):
    keep = sorted(set(g)-set(vs))
    p = tuple(keep.index(w) for v in vs for w in sorted(g[v]) if w not in vs)
    return norm(g.subgraph(keep)),p
def cut(g,e,f):
    h = g.copy()
    h.remove_edges_from([e,f])
    return h,e+f
def glue(A,B,links):
    g,p=A; h,q=B; n=len(g)
    f=nx.disjoint_union(g,h)
    f.add_edges_from((p[i],n+q[j]) for i,j in links)
    return f,tuple(v for i,v in enumerate(p) if all(i!=a for a,b in links))+tuple(
        n+w for j,w in enumerate(q) if all(j!=b for a,b in links))
def ok(A):
    g,p=A; n=len(g)+bool(p)
    if any(g.degree(v)+p.count(v)!=3 for v in g): return False
    es=list(g.edges())+[(v,len(g)) for v in p]
    adj=[[] for _ in range(n)]
    for k,(v,w) in enumerate(es):
        adj[v].append((w,k)); adj[w].append((v,k))
    order=[0]; par={0:(0,-1)}
    for v in order:
        for w,k in adj[v]:
            if w not in par: par[w]=(v,k); order.append(w)
    if len(order)!=n: return False
    tree={k for w,k in par.values()}; col=[0]*len(es); acc=[0]*n
    for k,(v,w) in enumerate(es):
        if k not in tree:
            col[k]=1<<k; acc[v]^=col[k]; acc[w]^=col[k]
    for v in order[:0:-1]:
        w,k=par[v]; col[k]=acc[v]; acc[w]^=acc[v]
    idx={x:i for i,x in enumerate(col)}
    if 0 in idx or len(idx)!=len(es): return False
    stars={tuple(sorted(k for w,k in a)) for a in adj if len(a)==3}
    for i,x in enumerate(col):
        for j in range(i):
            k=idx.get(x^col[j],-1)
            if k>i and (j,i,k) not in stars: return False
    return True

def states(n):
    def go(t):
        if not t:
            yield (); return
        i,*r=t
        for j in r:
            for z in go([k for k in r if k!=j]):
                for b in (0,1): yield ((i,j,b),)+z
    return [s for l in range(0,n+1,2) for t in I.combinations(range(n),l) for s in go(t)]
st=states(4); ix={s:i for i,s in enumerate(st)}
def adjbits(g):
    return [sum(1<<w for w in g[v]) for v in range(len(g))]
def match(a,m,ed):
    if not m:
        yield ed; return
    t=m&-m; i=t.bit_length()-1; ns=a[i]&m
    while ns:
        u=ns&-ns; ns-=u; j=u.bit_length()-1
        ed.append((i,j))
        yield from match(a,m^t^u,ed)
        ed.pop()
def comps(ar,full):
    while full:
        todo=full&-full; comp=todo
        while todo:
            t=todo&-todo; todo-=t
            new=ar[t.bit_length()-1]&~comp
            todo|=new; comp|=new
        full^=comp
        yield comp
def fact(A):
    g,p=A; a=adjbits(g); full=(1<<len(g))-1; best={}; hist=Counter()
    for l in range(0,len(p)+1,2):
        for active in I.combinations(range(len(p)),l):
            off=[p[i] for i in range(len(p)) if i not in active]
            if len(off)!=len(set(off)): continue
            activebits=sum(1<<p[i] for i in active) if len(set(p))==len(p) else None
            for m in match(a,full^sum(1<<v for v in off),[]):
                ar=a.copy()
                for v,w in m: ar[v]^=1<<w; ar[w]^=1<<v
                paths=[]; odd=0
                for c in comps(ar,full):
                    if activebits is not None and not activebits&c:
                        odd+=c.bit_count()%2; continue
                    e=[i for i in active if c>>p[i]&1]
                    if e:
                        assert len(e)==2
                        paths.append((*e,(c.bit_count()-1)%2))
                    else: odd+=c.bit_count()%2
                if not p: hist[odd]+=1
                elif odd<=2:
                    k=ix[tuple(sorted(paths))]
                    best[k]=min(best.get(k,3),odd)
    return tuple(sorted(best.items())) if p else dict(sorted(hist.items()))
rot=[[ix[tuple(sorted((min(a[i],a[j]),max(a[i],a[j]),b) for i,j,b in s))]
      for s in st] for a in perm]
def table(close):
    links=list(zip(range(4),range(4,8))) if close else [(2,4),(3,5)]
    out={} if close else {0:0,1:1,6:2,7:3}
    d={}
    for i,s in enumerate(st):
        for j,t in enumerate(st):
            es=list(s)+[(4+x,4+y,k) for x,y,k in t]
            active={v for x,y,k in es for v in (x,y)}
            if any((x in active)!=(y in active) for x,y in links): continue
            es += [(x,y,1) for x,y in links if x in active]
            par=list(range(8))
            def root(v):
                while par[v]!=v: v=par[v]
                return v
            for x,y,k in es: par[root(x)]=root(y)
            paths=[]; odd=0
            for r in {root(v) for v in active}:
                ends=sorted(out[v] for v in active if root(v)==r and v in out)
                b=sum(k for x,y,k in es if root(x)==r)%2
                if ends: paths.append((*ends,b))
                else: odd+=b
            d[i,j]=ix[tuple(sorted(paths))],odd
    return d
op=table(False); cl=table(True)
def cat(a,b):
    z={}
    for i,x in a:
        for j,y in b:
            r=op.get((i,j))
            if r and x+y+r[1]<=2: z[r[0]]=min(z.get(r[0],3),x+y+r[1])
    return tuple(sorted(z.items()))
def forbidden(a):
    mask=0
    for i,x in a:
        for j in range(len(st)):
            r=cl.get((i,j))
            if r:
                for y in range(3-x-r[1]): mask|=1<<(3*j+y)
    return mask

def certify(g):
    es=sorted((min(u,v),max(u,v)) for u,v in g.edges())
    idx={e:i for i,e in enumerate(es)}
    lg=nx.line_graph(g); clauses=[]
    for i in range(len(es)):
        row=list(range(6*i+1,6*i+7)); clauses.append(row)
        clauses.extend([-x,-y] for x,y in I.combinations(row,2))
    for e in lg:
        i=idx[tuple(sorted(e))]
        for f,d in nx.single_source_shortest_path_length(lg,e,cutoff=2).items():
            j=idx[tuple(sorted(f))]
            if j>i:
                for c in range(0 if d==1 else 2,6):
                    clauses.append([-(6*i+c+1),-(6*j+c+1)])
    with Solver(name='g4',bootstrap_with=clauses) as s:
        if not s.solve(): return "UNSAT-needs-proof"
        pos=set(s.get_model())
    cs=[next(c for c in range(6) if 6*i+c+1 in pos) for i in range(len(es))]
    for (i,e),(j,f) in I.combinations(enumerate(es),2):
        if cs[i]==cs[j]:
            assert set(e).isdisjoint(f)
            assert cs[i]<2 or not any(g.has_edge(x,y) for x in e for y in f)
    return ''.join(map(str,cs))

D=defaultdict(dict); seen=defaultdict(set); found=[]; tested=0
def emit(g,tag):
    global tested
    tested+=1
    if not ok((g,())) or any(nx.is_isomorphic(g,h) for h in found): return
    hist=fact((g,()))
    if not hist or min(hist)!=4: return
    found.append(g)
    print("MEMBER",len(found),tag,repr(nx.to_graph6_bytes(g,header=False).strip().decode()),
          hist,certify(g),flush=True)
    if len(found)>=16: raise SystemExit
def insert(A,s,tag):
    g,p=A; n=len(g)
    if s in seen[n]: return
    # Pareto pruning: a more restrictive boundary profile is preferable when
    # looking for a witness. This need not retain all isomorphism classes.
    m=sum(((8-(1<<k))<<(3*i)) for i,k in s)
    if any(v[0]&m==v[0] for v in D[n].values()):
        seen[n].add(s); return
    orb={}
    for a,r in zip(perm,rot):
        z=tuple(sorted((r[i],k) for i,k in s))
        if z not in orb: orb[z]=(g,tuple(p[a.index(i)] for i in range(4)))
    for z,B in orb.items():
        seen[n].add(z)
        mask=sum((8-(1<<k))<<(3*i) for i,k in z)
        for k in [k for k,v in D[n].items() if v[0]&mask==mask]: del D[n][k]
        D[n][z]=(mask,B,tag)
    block=forbidden(s)
    for z,(mask,B,u) in D[44-n].items():
        if not block&mask:
            h,_=glue(A,B,list(enumerate(range(4))))
            emit(h,tag+"/"+u)
def seed(A,t):
    if ok(A): insert(A,fact(A),t)

J=minus(P,(0,1)); T=minus(P,(0,1,2))
seed(J,"I")
for e,f in I.combinations(P.edges(),2):
    if len(set(e+f))==4: seed(cut(P,e,f),"H")
for i,j in I.combinations(range(5),2):
    if T[1][i]!=T[1][j]: seed(glue(T,(nx.empty_graph(1),(0,0,0)),[(i,0),(j,1)]),"Tv")
for ids in I.combinations(range(5),3):
    for js in I.permutations(range(5),3): seed(glue(T,T,list(zip(ids,js))),"TT")
seed((nx.path_graph(2),(0,0,1,1)),"edge")
seed((nx.cycle_graph(4),(0,1,2,3)),"square")

closed=defaultdict(list)
def addclosed(g,t):
    if not any(nx.is_isomorphic(g,h) for h,_ in closed[len(g)]):
        closed[len(g)].append((g,t))
# Non-3-edge-colorability of these extra seeds is not assumed by the tests.
for e,f in I.combinations(P.edges(),2):
    if len(set(e+f))<4: continue
    for a in perm:
        # Nontrivial dot products: each deleted-vertex connector is split
        # between the two deleted edges.
        if a[0]//2==a[1]//2: continue
        g,_=glue(J,cut(P,e,f),list(enumerate(a)))
        if ok((g,())): addclosed(g,"dot18")
    if len(closed[18])>=2: break
for flips in I.product(range(2),repeat=3):
    h=nx.empty_graph(0)
    for _ in range(3): h=nx.disjoint_union(h,T[0])
    h.add_node(21)
    for i,f in enumerate(flips):
        p=T[1]; j=(i+1)%3
        h.add_edge(7*i+p[2],21)
        for k in (0,1): h.add_edge(7*i+p[3+k],7*j+p[k^f])
    addclosed(h,"Loupekine")
g=nx.empty_graph(20)
for i in range(5):
    j=(i+1)%5
    for k in (1,2,3): g.add_edge(4*i,4*i+k)
    g.add_edge(4*i+1,4*j+1)
    g.add_edge(4*i+2,4*j+(3 if i==4 else 2))
    g.add_edge(4*i+3,4*j+(2 if i==4 else 3))
addclosed(g,"J5")
for n in sorted(closed):
    for g,t in closed[n]:
        for e in g.edges(): seed(minus(g,e),t+"-vv")
        for e,f in I.combinations(g.edges(),2):
            if len(set(e+f))==4: seed(cut(g,e,f),t+"-ee")
print("initial Pareto sizes",{n:len(d) for n,d in D.items() if d},
      "seconds",round(time.monotonic()-start,1),flush=True)

# Seed another topology: split an odd ring of three Petersen negators
# at a vertex/edge of its attachment, not necessarily along a two-link join.
# Then run the conservative 4-pole search in ascending order.
for n in range(4,43,2):
    tries=0
    for l in range(2,n//2+1,2):
        r=n-l
        for a,(ma,A,ta) in D[l].items():
            for b,(mb,B,tb) in D[r].items():
                tries+=1
                if tries%2048==0 and time.monotonic()-start>276:
                    print("STOP",n,l,"candidate joins",tested,"members",len(found),flush=True)
                    raise SystemExit
                z=cat(a,b)
                if z in seen[n]: continue
                m=sum((8-(1<<k))<<(3*i) for i,k in z)
                if any(v[0]&m==v[0] for v in D[n].values()):
                    seen[n].add(z); continue
                C=glue(A,B,[(2,0),(3,1)])
                if ok(C): insert(C,z,"("+ta+","+tb+")")
    print("order",n,"nondominated",len(D[n]),"joins",tries,
          "candidate closures",tested,"members",len(found),"seconds",round(time.monotonic()-start,1),flush=True)
```
