```python
import itertools as I, time, base64, zlib
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx
from pysat.solvers import Glucose4
from pysat.formula import IDPool

t0=time.monotonic()
@lru_cache(None)
def norm(t):
    d={a:i for i,a in enumerate(dict.fromkeys(t))}
    return tuple(d[a] for a in t)
U=sorted({norm(t) for t in I.product(range(4),repeat=4) if t[0]!=t[1] and t[2]!=t[3]})
ix={p:i for i,p in enumerate(U)}
assert len(U)==7
def parents():
    D={4:[nx.complete_graph(4)]}
    for n in (6,8,10,12):
        out=[]; buckets=defaultdict(list)
        def add(h):
            key=tuple(sorted(tuple(sorted(d.values())) for _,d in nx.all_pairs_shortest_path_length(h)))
            if any(nx.is_isomorphic(h,g) for g in buckets[key]): return
            buckets[key].append(h); out.append(h)
        for g in D[n-2]:
            for (a,b),(c,d) in I.combinations(g.edges(),2):
                h=g.copy(); h.remove_edges_from([(a,b),(c,d)])
                h.add_edges_from([(a,n-2),(b,n-2),(c,n-1),(d,n-1),(n-2,n-1)])
                add(h)
        for g in D.get(n-4,[]):
            a,b,c,d=range(n-4,n)
            for x,y in g.edges():
                h=g.copy(); h.remove_edge(x,y)
                h.add_edges_from([(x,a),(y,b),(a,c),(a,d),(b,c),(b,d),(c,d)])
                add(h)
        for i in range(4,(n-2)//2+1,2):
            for g,h in I.product(D[i],D[n-2-i]):
                for (a,b),(c,d) in I.product(g.edges(),h.edges()):
                    u=nx.union(g,nx.relabel_nodes(h,{v:v+i for v in h}))
                    u.remove_edges_from([(a,b),(c+i,d+i)])
                    u.add_edges_from([(a,n-2),(b,n-2),(c+i,n-1),(d+i,n-1),(n-2,n-1)])
                    add(u)
        D[n]=out
    assert [len(x) for x in D.values()]==[1,2,5,19,85]
    return D

def local(F,X,row,k):
    for a in range(k): F.append([-X[u][a] for u in row])
    for p in I.permutations(range(k),3): F.append([-X[u][a] for u,a in zip(row,p)])
def exact1(F,x):
    F.append(x)
    F.extend([-a,-b] for a,b in I.combinations(x,2))
def full(A,k):
    X=[[v*k+1+a for a in range(k)] for v in range(len(A))]
    F=[]
    for v,row in enumerate(A):
        exact1(F,X[v])
        for w in row:
            if w>v: F.extend([-a,-b] for a,b in zip(X[v],X[w]))
        if len(row)==3: local(F,X,row,k)
        else: assert len(row)==1
    return F
def colors(M,A,k):
    c=[next(a for a in range(k) if M[k*v+a]>0) for v in range(len(A))]
    for v,row in enumerate(A):
        seen={c[w] for w in row}
        assert c[v] not in seen and (len(row)==1 or len(seen)==2)
    return c

# Each edge network has two cuts, directed from left to right.
# Its four boundary entries are (left exterior,left port,right port,right exterior).
# A bare edge is the identity transition, but keep track of its zero size.
idmask=1<<ix[(0,1,0,1)]
wire=(idmask,idmask,False)
rep={wire:('W',)}
def seed(g,a,b):
    n=len(g); A=[sorted(g[v]) for v in range(n)]+[[a],[b]]
    A[a].append(n); A[b].append(n+1); B=(n,a,b,n+1)
    masks=[]
    for k in (4,5):
        h=0
        with Glucose4(bootstrap_with=full(A,k)) as s:
            for i,p in enumerate(U):
                if s.solve(assumptions=[1+k*v+x for v,x in zip(B,p)]):
                    c=colors(s.get_model(),A,k)
                    assert tuple(c[v] for v in B)==p
                    h|=1<<i
        masks.append(h)
    assert not (masks[0]&~masks[1])
    rep.setdefault((*masks,True),('B',g,a,b))
    rev=tuple(sum(1<<ix[norm(p[::-1])] for i,p in enumerate(U) if h>>i&1) for h in masks)
    rep.setdefault((*rev,True),('B',g,b,a))

for n,gs in parents().items():
    num=0
    for g in gs:
        aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        for a,b in g.edges():
            e=tuple(sorted((a,b)))
            if any(tuple(sorted((f[a],f[b])))<e for f in aut): continue
            h=g.copy(); h.remove_edge(a,b)
            if nx.is_connected(h): seed(h,a,b); num+=1
    print('edge-opened parent order',n,'eligible edge orbits',num,'cumulative network signatures',len(rep),flush=True)

tables={}
for k in (4,5):
    ser=[[0]*7 for _ in U]; par=[[0]*7 for _ in U]
    for q,(a,b,c,d) in enumerate(U):
        for x,y in I.permutations(range(k),2):
            u=ix[norm((a,b,x,y))]; v=ix[norm((x,y,c,d))]
            ser[u][v]|=1<<q
        for x,y,z,w in I.product(range(k),repeat=4):
            if b in (x,z) or c in (y,w) or len({a,x,z})!=2 or len({d,y,w})!=2: continue
            u=ix[norm((b,x,y,c))]; v=ix[norm((b,z,w,c))]
            par[u][v]|=1<<q
    tables[k,'S']=ser; tables[k,'P']=par
@lru_cache(None)
def compose(k,op,x,y):
    t=tables[k,op]; z=0
    for i in range(7):
        if x>>i&1:
            for j in range(7):
                if y>>j&1: z|=t[i][j]
    return z
for k in (4,5):
    for M in range(128):
        assert compose(k,'S',M,idmask)==compose(k,'S',idmask,M)==M
while True:
    old=list(rep)
    for x,y in I.product(old,repeat=2):
        for op in ('S','P'):
            if op=='P' and not (x[2] or y[2]): continue
            h=tuple(compose(k,op,x[k-4],y[k-4]) for k in (4,5))+(x[2] or y[2] or op=='P',)
            assert not (h[0]&~h[1])
            rep.setdefault(h,(op,x,y))
    if len(rep)==len(old): break
    print('series/parallel closure size',len(rep),flush=True)
print('fixed point count',len(rep),'distinct (four,five) masks',
      len({(a,b) for a,b,_ in rep}),'strict mask inclusions',
      len({(a,b) for a,b,_ in rep if a!=b}),flush=True)

def build(sig):
    z=rep[sig]; op=z[0]
    if op=='W': return None
    if op=='B':
        g,a,b=z[1:]
        return [sorted(g[v]) for v in range(len(g))],a,b
    g,h=build(z[1]),build(z[2])
    if op=='S':
        if g is None: return h
        if h is None: return g
        G,a,b=g; H,c,d=h; n=len(G)
        G.extend([[n+w for w in row] for row in H])
        G[b].append(n+c); G[n+c].append(b)
        return G,a,n+d
    G=[[],[]]
    for piece in (g,h):
        if piece is None: G[0].append(1); G[1].append(0); continue
        H,c,d=piece; n=len(G); G.extend([[n+w for w in row] for row in H])
        G[0].append(n+c); G[n+c].append(0); G[1].append(n+d); G[n+d].append(1)
    return G,0,1

# Cross-check every derived relation against an independently encoded real graph.
for sig,z in rep.items():
    if z[0] not in ('S','P'): continue
    G,a,b=build(sig)
    assert all(v not in row and len(set(row))==len(row) for v,row in enumerate(G))
    n=len(G); G.extend([[a],[b]]); G[a].append(n); G[b].append(n+1)
    for k in (4,5):
        with Glucose4(bootstrap_with=full(G,k)) as s:
            mask=sum(1<<i for i,p in enumerate(U)
                     if s.solve(assumptions=[1+k*v+x for v,x in zip((n,a,b,n+1),p)]))
            assert mask==sig[k-4]
print('all derived signatures validated on their concrete representatives',flush=True)

types=defaultdict(int); source={}
for q in range(7):
    avail={a for a,b,_ in rep if b>>q&1}
    for A in avail:
        if any(c!=A and c&A==c for c in avail): continue
        types[A]|=1<<q
        source[A,q]=next(s for s in rep if s[0]==A and s[1]>>q&1)
choices=sorted(types)
print('conditionally minimal four masks and supported five masks',sorted(types.items()),'orbit order',U,flush=True)

def blueprint(o,k):
    pool=IDPool(); F=[]
    es=[(j,(j+1)%5) for j in range(5)]+[(j,o.index(j)+5) for j in range(5)]
    X=[[pool.id(('col',v,a)) for a in range(k)] for v in range(30)]
    for x in X: exact1(F,x)
    row=[[] for _ in range(10)]; Q=[]
    for j,(u,v) in enumerate(es):
        a,b=10+2*j,11+2*j
        row[u].append(a); row[v].append(b)
        qs=[pool.id(('orbit',j,q)) for q in range(7)]
        exact1(F,qs); Q.append(qs)
        for s,t in ((u,a),(b,v)):
            F.extend([-x,-y] for x,y in zip(X[s],X[t]))
        for cut1,cut2 in I.product(I.permutations(range(k),2),repeat=2):
            p=cut1+cut2
            F.append([-X[w][c] for w,c in zip((u,a,b,v),p)]+[qs[ix[norm(p)]]])
    for i in range(5):
        u=5+i; v=5+(i+1)%5
        row[u].append(v); row[v].append(u)
        F.extend([-x,-y] for x,y in zip(X[u],X[v]))
    for r in row: local(F,X,r,k)
    return pool,F,X,Q,es

P=sorted((p for p in I.product(range(4),repeat=5) if all(p[i]!=p[i-1] for i in range(5)) and norm(p)==p),
         key=lambda p:(-len(set(p)),p))
ORD=[(0,1,2,3,4),(0,1,2,4,3),(0,1,3,4,2),(0,2,4,1,3)]
def materialize(es,sel,states):
    G=[[] for _ in range(10)]
    def join(u,v): G[u].append(v); G[v].append(u)
    for i in range(5): join(5+i,5+(i+1)%5)
    for (u,v),a,q in zip(es,sel,states):
        z=build(source[a,q])
        if z is None: join(u,v); continue
        H,s,t=z; n=len(G); G.extend([[n+w for w in r] for r in H])
        join(u,n+s); join(n+t,v)
    G=[sorted(r) for r in G]
    assert all(len(set(r))==len(r)==3 and i not in r for i,r in enumerate(G))
    with Glucose4(bootstrap_with=full(G,5)) as s:
        assert s.solve(assumptions=[1+5*(5+i)+i for i in range(5)])
        w=colors(s.get_model(),G,5)
    F=full(G,4)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        assert not s.solve(); pf=s.get_proof()
    print('HIT sorted adjacency',G,'five',w,'four clauses',len(F),'DRAT lines',len(pf),flush=True)
    print('DRAT zlib/base64',base64.b64encode(zlib.compress(('\n'.join(pf)+'\n').encode())).decode(),flush=True)
    raise SystemExit

def design(o):
    pool,F,X,Q,es=blueprint(o,5)
    for i in range(5): F.append([X[5+i][i]])
    D=[]; Z=[]
    for j in range(10):
        row={a:pool.id(('design',j,a)) for a in choices}; exact1(F,list(row.values())); D.append(row)
        z=[pool.id(('four-supported',j,q)) for q in range(7)]; Z.append(z)
        for q in range(7):
            F.append([-Q[j][q]]+[x for a,x in row.items() if types[a]>>q&1])
            for a,x in row.items(): F.append([-x,z[q] if a>>q&1 else -z[q]])
    _,f,Y,V,_=blueprint(o,4)
    rounds=blocks=0; end=time.monotonic()+56
    with Glucose4(bootstrap_with=F) as ds, Glucose4(bootstrap_with=f) as fs:
        while time.monotonic()<end:
            ds.conf_budget(3000); ans=ds.solve_limited()
            if ans is None: continue
            if not ans:
                print(o,'design UNSAT; tuples',rounds,'four-cover rectangles',blocks,'seconds',round(time.monotonic()-t0,1),flush=True)
                return
            m=set(d for d in ds.get_model() if d>0)
            sel=[next(a for a,x in row.items() if x in m) for row in D]
            states=[next(i for i,x in enumerate(row) if x in m) for row in Q]
            ass=[-x for a,row in zip(sel,V) for i,x in enumerate(row) if not a>>i&1]
            rounds+=1; any4=False
            for p in P:
                if fs.solve(assumptions=ass+[Y[5+i][a] for i,a in enumerate(p)]):
                    any4=True; fm=set(d for d in fs.get_model() if d>0)
                    pat=[next(i for i,x in enumerate(row) if x in fm) for row in V]
                    assert all(a>>i&1 for a,i in zip(sel,pat))
                    ds.add_clause([-Z[j][i] for j,i in enumerate(pat)])
                    blocks+=1
            if not any4: materialize(es,sel,states)
    print(o,'unresolved; tuples',rounds,'four-cover rectangles',blocks,flush=True)
for o in ORD: design(o)
```
