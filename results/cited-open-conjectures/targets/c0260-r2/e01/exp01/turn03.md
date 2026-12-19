```python
import itertools as it
import time
from collections import defaultdict, Counter
import networkx as nx
from pysat.solvers import Solver

start = time.monotonic()
P = nx.petersen_graph()
perms = list(it.permutations(range(4)))

def minus(g, vs):
    vs = set(vs)
    keep = sorted(set(g)-vs)
    p = tuple(keep.index(w) for v in sorted(vs) for w in sorted(g[v]) if w not in vs)
    return nx.relabel_nodes(g.subgraph(keep), {v:i for i,v in enumerate(keep)}), p

def cut(g,e,f):
    h = g.copy()
    h.remove_edges_from([e,f])
    return h, tuple(e+f)

def glue(A,B,pairs):
    g,p = A
    h,q = B
    n = len(g)
    f = nx.disjoint_union(g,h) if list(g)==list(range(n)) and list(h)==list(range(len(h))) else nx.compose(g,nx.relabel_nodes(h,{v:n+v for v in h}))
    f.add_edges_from((p[i],n+q[j]) for i,j in pairs)
    return f, tuple(p[i] for i in range(len(p)) if all(a!=i for a,b in pairs))+tuple(n+q[j] for j in range(len(q)) if all(b!=j for a,b in pairs))

def good(g, p=()):
    # Augment a pole by a degree-four apex. The columns of a fundamental
    # cycle basis XOR to zero on precisely the cuts. Permit only vertex
    # stars among the cuts of size <=3. Parallel apex edges have distinct IDs.
    n=len(g)+bool(p)
    es=list(g.edges())+[(v,len(g)) for v in p]
    adj=[[] for _ in range(n)]
    for k,(u,v) in enumerate(es):
        adj[u].append((v,k)); adj[v].append((u,k))
    parent={0:(-1,-1)}
    order=[0]
    for v in order:
        for w,k in adj[v]:
            if w not in parent:
                parent[w]=(v,k); order.append(w)
    if len(order)!=n:
        return False
    tree={k for u,k in parent.values()}
    cols=[0]*len(es); acc=[0]*n
    for k,(u,v) in enumerate(es):
        if k not in tree:
            cols[k]=1<<k
            acc[u]^=cols[k]; acc[v]^=cols[k]
    for v in reversed(order[1:]):
        u,k=parent[v]; cols[k]=acc[v]; acc[u]^=acc[v]
    if 0 in cols or len(set(cols))!=len(cols):
        return False
    ids={c:k for k,c in enumerate(cols)}
    stars={tuple(sorted(k for _,k in ns)) for ns in adj if len(ns)==3}
    for i,x in enumerate(cols):
        for j in range(i):
            k=ids.get(x^cols[j],-1)
            if k>i and (j,i,k) not in stars:
                return False
    return True

def matchings(g,mask):
    adj=[sum(1<<w for w in g[v]) for v in range(len(g))]
    def rec(m,edges):
        if not m:
            yield edges
        else:
            t=m&-m; u=t.bit_length()-1; ns=adj[u]&m
            while ns:
                s=ns&-ns; ns-=s
                yield from rec(m^s^t,edges+[(u,s.bit_length()-1)])
    yield from rec(mask,[])

states=[()]
for i,j in it.combinations(range(4),2):
    states.extend([((i,j,b),) for b in range(2)])
for j in (1,2,3):
    i,k=sorted({1,2,3}-{j})
    states.extend([((0,j,b),(i,k,c)) for b,c in it.product(range(2),repeat=2)])
ind={p:i for i,p in enumerate(states)}
def prof(g,p):
    adj=[sum(1<<w for w in g[v]) for v in range(len(g))]
    full=(1<<len(g))-1; best={}
    for off in ((),*it.combinations(range(4),2),(0,1,2,3)):
        exc={p[i] for i in off}
        if len(exc)!=len(off): continue
        for m in matchings(g,full^sum(1<<v for v in exc)):
            ar=adj.copy()
            for u,v in m:
                ar[u]^=1<<v; ar[v]^=1<<u
            rest=full; paths=[]; odd=0
            while rest:
                stack=rest&-rest; comp=0
                while stack:
                    t=stack&-stack; stack-=t
                    comp|=t
                    stack|=ar[t.bit_length()-1]&~comp
                rest^=comp
                ends=[i for i in range(4) if i not in off and (comp>>p[i])&1]
                if ends:
                    assert len(ends)==2
                    paths.append((*ends,(comp.bit_count()-1)%2))
                else: odd+=comp.bit_count()%2
            key=ind[tuple(sorted(paths))]
            if odd<=2: best[key]=min(best.get(key,3),odd)
    return tuple(sorted(best.items()))

rot=[[ind[tuple(sorted((min(a[i],a[j]),max(a[i],a[j]),b) for i,j,b in s))]
      for s in states] for a in perms]
def jointab(closed):
    arr={}
    links=list(zip(range(4),range(4,8))) if closed else [(2,4),(3,5)]
    out={} if closed else {0:0,1:1,6:2,7:3}
    for i,a in enumerate(states):
        for j,b in enumerate(states):
            es=list(a)+[(4+x,4+y,k) for x,y,k in b]
            used={v for x,y,k in es for v in (x,y)}
            if any((x in used)!=(y in used) for x,y in links): continue
            es += [(x,y,1) for x,y in links if x in used]
            par=list(range(8))
            def root(v):
                while par[v]!=v: v=par[v]
                return v
            for x,y,k in es: par[root(x)]=root(y)
            paths=[]; odd=0
            for r in {root(v) for v in used}:
                ends=sorted(out[v] for v in used if v in out and root(v)==r)
                k=sum(k for x,y,k in es if root(x)==r)%2
                if ends: paths.append((*ends,k))
                else: odd+=k
            arr[i,j]=(ind[tuple(sorted(paths))],odd)
    return arr
openj=jointab(False); closej=jointab(True)
def cat(a,b):
    best={}
    for i,x in a:
        for j,y in b:
            r=openj.get((i,j))
            if r is not None and x+y+r[1]<=2:
                best[r[0]]=min(best.get(r[0],3),x+y+r[1])
    return tuple(sorted(best.items()))
def forbidden(a):
    mask=0
    for i,x in a:
        for j in range(len(states)):
            r=closej.get((i,j))
            if r:
                for y in range(3-x-r[1]):
                    mask|=1<<(3*j+y)
    return mask

def certify(g):
    es=sorted(tuple(sorted(e)) for e in g.edges())
    line=nx.line_graph(g)
    norm=lambda e:tuple(sorted(e))
    ix={e:i for i,e in enumerate(es)}
    clauses=[]
    for i in range(len(es)):
        row=list(range(6*i+1,6*i+7))
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in it.combinations(row,2))
    for e in line:
        i=ix[norm(e)]
        for f,d in nx.single_source_shortest_path_length(line,e,cutoff=2).items():
            j=ix[norm(f)]
            if j>i:
                for c in range(0 if d==1 else 2,6):
                    clauses.append([-(6*i+c+1),-(6*j+c+1)])
    with Solver(name='g4',bootstrap_with=clauses) as s:
        if not s.solve(): return "UNSAT-needs-proof"
        pos=set(s.get_model())
    cs=[next(c for c in range(6) if 6*i+c+1 in pos) for i in range(len(es))]
    for (i,e),(j,f) in it.combinations(enumerate(es),2):
        if cs[i]!=cs[j]: continue
        assert set(e).isdisjoint(f)
        if cs[i]>=2: assert not any(g.has_edge(x,y) for x in e for y in f)
    return ''.join(map(str,cs))

def oddhist(g):
    h=Counter()
    for m in matchings(g,(1<<len(g))-1):
        f=g.copy(); f.remove_edges_from(m)
        h[sum(len(c)%2 for c in nx.connected_components(f))]+=1
    return dict(sorted(h.items()))

dp=defaultdict(dict)
masks=defaultdict(dict)
ans=[]; seen_template=Counter()
def insert(g,p,s,t):
    n=len(g)
    if s in dp[n]: return
    for a,ri in zip(perms,rot):
        z=tuple(sorted((ri[i],k) for i,k in s))
        if z in dp[n]: continue
        q=tuple(p[a.index(i)] for i in range(4))
        dp[n][z]=(g,q,t)
        masks[n][z]=sum(1<<(3*i+k) for i,k in z)
    if 44-n not in dp: return
    blocked=forbidden(s)
    for z,bm in list(masks[44-n].items()):
        if blocked&bm: continue
        h,q,u=dp[44-n][z]
        f,_=glue((g,p),(h,q),list(enumerate(range(4))))
        if len(f)!=44 or any(d!=3 for v,d in f.degree()) or not good(f): continue
        if any(nx.is_isomorphic(f,old) for old in ans): continue
        hist=oddhist(f)
        if not hist or min(hist)!=4: continue
        ans.append(f)
        print("MEMBER",len(ans),t,"/",u,repr(nx.to_graph6_bytes(f,nodelist=list(range(44)),header=False).strip().decode()),
              "2-factor histogram",hist,"coloring",certify(f),flush=True)
        if len(ans)>=12: raise SystemExit

def seed(A,t):
    g,p=A
    if good(g,p): insert(g,p,prof(g,p),t)
I=minus(P,(0,1)); T=minus(P,(0,1,2))
seed(I,"I")
for e,f in it.combinations(P.edges(),2):
    if len(set(e+f))==4: seed(cut(P,e,f),"H")
for i,j in it.combinations(range(5),2):
    if T[1][i]!=T[1][j]:
        seed(glue(T,(nx.empty_graph(1),(0,0,0)),[(i,0),(j,1)]),"Tv")
for ids in it.combinations(range(5),3):
    for js in it.permutations(range(5),3):
        seed(glue(T,T,list(zip(ids,js))),"TT")
seed((nx.path_graph(2),(0,0,1,1)),"edge")
seed((nx.cycle_graph(4),(0,1,2,3)),"square")

# Add poles cut from the Blanusa snarks. Cutting *after* joining can produce
# poles with boundary configurations that no linear chain realizes.
bl=[]
for e,f in it.combinations(P.edges(),2):
    if len(set(e+f))<4: continue
    for a in perms:
        g,_=glue(I,cut(P,e,f),list(enumerate(a)))
        if good(g) and not any(nx.is_isomorphic(g,h) for h in bl):
            bl.append(g)
    if len(bl)>=2: break
for bi,g in enumerate(bl):
    for e in g.edges(): seed(minus(g,e),"B%d-vv"%bi)
    for e,f in it.combinations(g.edges(),2):
        if len(set(e+f))==4: seed(cut(g,e,f),"B%d-ee"%bi)
print("seeded", {n:len(v) for n,v in dp.items()},round(time.monotonic()-start,1),flush=True)

# Every new four-pole may redistribute all four exterior ports before its
# next join. Each intermediate pole must survive the exact small-cut test.
for n in range(4,37,2):
    attempted=0
    for l in range(2,n//2+1,2):
        r=n-l
        for a,(g,p,t) in dp[l].items():
            for b,(h,q,u) in dp[r].items():
                attempted+=1
                if attempted%4096==0 and time.monotonic()-start>270:
                    print("STOP",n,l,attempted,"members",len(ans),flush=True)
                    raise SystemExit
                s=cat(a,b)
                if s in dp[n]: continue
                f,v=glue((g,p),(h,q),[(2,0),(3,1)])
                if all(f.degree(x)+v.count(x)==3 for x in f) and good(f,v):
                    insert(f,v,s,"("+t+","+u+")")
    print("order",n,"profiles",len(dp[n]),"joins",attempted,"members",len(ans),
          "seconds",round(time.monotonic()-start,1),flush=True)
```

