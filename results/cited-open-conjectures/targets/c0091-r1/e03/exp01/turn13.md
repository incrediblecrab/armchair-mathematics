```python
import itertools as I, time
from functools import lru_cache
from collections import defaultdict, Counter
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4

t0=time.monotonic()
K=range(4)
S=list(I.permutations(K,2))
@lru_cache(None)
def norm(t):
    d={v:i for i,v in enumerate(dict.fromkeys(t))}
    return tuple(d[v] for v in t)
U={n:sorted({norm(sum(t,())) for t in I.product(S,repeat=n)}) for n in (2,3)}
IX={n:{p:i for i,p in enumerate(U[n])} for n in U}
def mins(seq):
    out=[]
    for a in sorted(set(seq),key=lambda q:(q.bit_count(),q)):
        if not any((a&b)==b for b in out): out.append(a)
    return out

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
                h.add_edges_from([(a,n-2),(b,n-2),(c,n-1),(d,n-1),(n-2,n-1)]); add(h)
        for g in D.get(n-4,[]):
            a,b,c,d=range(n-4,n)
            for x,y in g.edges():
                h=g.copy(); h.remove_edge(x,y)
                h.add_edges_from([(x,a),(y,b),(a,c),(a,d),(b,c),(b,d),(c,d)]); add(h)
        for i in range(4,(n-2)//2+1,2):
            for g,h in I.product(D[i],D[n-2-i]):
                for (a,b),(c,d) in I.product(g.edges(),h.edges()):
                    u=nx.union(g,nx.relabel_nodes(h,{v:v+i for v in h}))
                    u.remove_edges_from([(a,b),(c+i,d+i)])
                    u.add_edges_from([(a,n-2),(b,n-2),(c+i,n-1),(d+i,n-1),(n-2,n-1)]); add(u)
        D[n]=out
    assert [len(v) for v in D.values()]==[1,2,5,19,85]
    return D

def cnf(A,k):
    F=[]
    for v,row in enumerate(A):
        X=[1+k*v+a for a in range(k)]
        F.append(X); F.extend([-a,-b] for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend([-a,-(a+k*(w-v))] for a in X)
        if len(row)==1: continue
        assert len(row)==3
        u,w,z=[1+k*t for t in row]
        F.extend([-u-a,-w-a,-z-a] for a in range(k))
        F.extend([-u-a,-w-b,-z-c] for a,b,c in I.permutations(range(k),3))
    return F
PS=list(I.permutations(range(3)))
PM=[[IX[3][norm(tuple(z for j in p for z in s[2*j:2*j+2]))] for s in U[3]] for p in PS]
empty=Counter()
seedcount=Counter()
def sig(g,pts):
    n=len(g); d=len(pts)
    A=[sorted(g[v]) for v in range(n)]+[[u] for u in pts]
    for j,u in enumerate(pts): A[u].append(n+j)
    B=(n,pts[0],pts[1],n+1) if d==2 else tuple(v for j,u in enumerate(pts) for v in (n+j,u))
    with Glucose4(bootstrap_with=cnf(A,4)) as s:
        m=sum(1<<i for i,p in enumerate(U[d]) if s.solve(assumptions=[1+4*v+a for v,a in zip(B,p)]))
    seedcount[d]+=1
    if not m:
        with Glucose4(bootstrap_with=cnf(A,5)) as s:
            empty[d,s.solve()]+=1
    return m

# Unlike a purely colour-based antichain, keep the physical partition of
# the three ports. Also distinguish a bare edge from a nonempty two-pole.
wire=1<<IX[2][(0,1,0,1)]
M2=set(); M3=defaultdict(set)
def reg(g,t):
    m=sig(g,t)
    if m:
        for p,pm in zip(PS,PM):
            q=norm(tuple(t[i] for i in p))
            M3[q].add(sum(1<<j for i,j in enumerate(pm) if m>>i&1))
reg(nx.empty_graph(1),(0,0,0))
for gs in parents().values():
    for g in gs:
        aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        for v in g:
            if any(f[v]<v for f in aut): continue
            h=g.copy(); h.remove_node(v)
            if nx.is_connected(h):
                h=nx.convert_node_labels_to_integers(h,ordering='sorted')
                reg(h,tuple(sorted(v for v in h if h.degree(v)==2)))
        for a,b in g.edges():
            e=tuple(sorted((a,b)))
            if any(tuple(sorted((f[a],f[b])))<e for f in aut): continue
            h=g.copy(); h.remove_edge(a,b)
            if nx.is_connected(h):
                m=sig(h,(a,b))
                if m:
                    M2.add(m)
                    M2.add(sum(1<<IX[2][norm(p[::-1])] for i,p in enumerate(U[2]) if m>>i&1))
print('seed counts (2=edge-opened,3=vertex-opened including bare vertex)',dict(seedcount),
      'four-empty by arity and unpinned-five SAT',dict(empty),flush=True)
assert not any(five and count for (_,five),count in empty.items())

ser=[[0]*7 for _ in range(7)]; par=[[0]*7 for _ in range(7)]
for q,(a,b,c,d) in enumerate(U[2]):
    for x,y in S:
        ser[IX[2][norm((a,b,x,y))]][IX[2][norm((x,y,c,d))]]|=1<<q
    for x,y,z,w in I.product(K,repeat=4):
        if b in (x,z) or c in (y,w) or len({a,x,z})!=2 or len({d,y,w})!=2: continue
        par[IX[2][norm((b,x,y,c))]][IX[2][norm((b,z,w,c))]]|=1<<q
def two(a,b,tab):
    m=0
    for i,j in I.product(range(7),repeat=2):
        if a>>i&1 and b>>j&1: m|=tab[i][j]
    return m

@lru_cache(None)
def decorate(m,j,h):
    out=0
    for i,p in enumerate(U[3]):
        if not m>>i&1: continue
        a,b=p[2*j:2*j+2]
        for e,c in S:
            if h>>IX[2][norm((b,a,c,e))]&1:
                out|=1<<IX[3][norm(p[:2*j]+(e,c)+p[2*j+2:])]
    return out

def matrices(rs):
    return {(e,c):np.array([[[bool(r>>IX[3][norm((e,c,x,y,w,z))]&1)
                              for z,w in S] for x,y in S] for r in rs],dtype=bool)
            for e,c in S}
def pack(a):
    s=a.shape[:-2]; h=np.zeros(s+(24,),dtype=np.uint8)
    h[...,:18]=np.packbits(a.reshape(s+(144,)),axis=-1)
    return h.view(np.uint64)
def products(rs):
    R=len(rs); T=matrices(rs)
    double=np.zeros((R,R),dtype=np.uint8)
    for i,(a,b,c,d) in enumerate(U[2]):
        ok=(T[a,b][:,None,:,:]&T[d,c].transpose(0,2,1)[None,:,:,:]).any(axis=(-1,-2))
        double|=ok.astype(np.uint8)<<i
    tri=np.zeros((R,R,R,2),dtype=np.uint64)
    prods={s:pack(T[0,1][:,None]@t[None,:]) for s,t in T.items()}
    ends={s:pack(t.transpose(0,2,1)) for s,t in T.items()}
    for i,(_,__,c,d,e,f) in enumerate(U[3]):
        l,h=prods[c,d],ends[e,f]
        ok=np.logical_or.reduce([(l[:,:,None,j]&h[None,None,:,j])!=0 for j in range(3)])
        tri[...,i//64]|=ok.astype(np.uint64)<<np.uint64(i%64)
    ts={int(x)|(int(y)<<64) for x,y in np.unique(tri.reshape(-1,2),axis=0)}
    return double,ts

A=mins(M2); B={q:mins(v) for q,v in M3.items()}
for it in range(20):
    aa=set(A); bb={q:set(ms) for q,ms in B.items()}
    for a in A:
        for b in A+[wire]:
            aa.add(two(a,b,ser)); aa.add(two(b,a,ser))
            aa.add(two(a,b,par)); aa.add(two(b,a,par))
    for q,ms in B.items():
        for j in range(3):
            qq=norm(q[:j]+(3,)+q[j+1:])
            bb.setdefault(qq,set()).update(decorate(m,j,h) for m in ms for h in A)
    rs=sorted(set().union(*B.values())); ix={a:i for i,a in enumerate(rs)}
    doubles,ts=products(rs)
    # Joining two ports from each of disjoint fragments makes parallel edges
    # exactly if BOTH fragments have those two ports on the same vertex.
    for q,ms in B.items():
        for qq,ns in B.items():
            if q[1]==q[2] and qq[1]==qq[2]: continue
            aa.update(map(int,np.unique(doubles[np.ix_([ix[m] for m in ms],[ix[n] for n in ns])])))
    bb.setdefault((0,1,2),set()).update(ts)
    newA=mins(aa); newB={q:mins(v) for q,v in bb.items()}
    print('iteration',it,'nonbare two minima',newA,'three minima by physical partition',
          {q:len(v) for q,v in sorted(newB.items())},flush=True)
    assert 0 not in newA and all(0 not in v for v in newB.values())
    if newA==A and newB==B: break
    A,B=newA,newB
else: raise RuntimeError('fixed point not reached')

# Exactly the allowed endpoint tile classes for a five-distinct-terminal cap:
# each leaf contributes ports 0 and 1, which cannot lie on the same vertex.
leaf=mins(a for q,ms in B.items() if q[0]!=q[1] for a in ms)
mid=mins(set().union(*B.values()))
T=matrices(mid)
O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
P=sorted((p for p in I.product(K,repeat=5) if all(p[i]!=p[i-1] for i in range(5))
          and norm(p)==p),key=lambda p:(-len(set(p)),p))
assert len(O)==12 and len(P)==10
@lru_cache(None)
def ends(e0,c0,e1,c1,left):
    ids=[]
    for x,y in S:
        e,c=(y,x) if left else (x,y)
        ids.append(sum(1<<IX[3][p] for p in {norm((e0,a,e1,b,e,c)) for a in c0 for b in c1}))
    return np.array([[bool(a&m) for m in ids] for a in leaf],dtype=bool)
stats=Counter(); bad=[]; minfour=5; minthree=5
for o in O:
    n4=np.zeros((len(mid),len(leaf),len(leaf)),dtype=np.uint8)
    n3=n4.copy()
    for p in P:
        E=[None]*5; C=[None]*5
        for i,j in enumerate(o):
            e=p[i]; a,b=p[i-1],p[(i+1)%5]; E[j]=e
            C[j]=tuple(c for c in K if c!=e and (c!=a if a==b else c in (a,b)))
        L=ends(E[0],C[0],E[1],C[1],True)
        H=np.logical_or.reduce([T[E[2],c] for c in C[2]])
        D=ends(E[3],C[3],E[4],C[4],False)
        count=n4 if len(set(p))==4 else n3
        count+=(L[None,:,:]@H@D.T).astype(np.uint8)
    stats.update(Counter(map(int,(n4+n3).ravel())))
    minfour=min(minfour,int(n4.min())); minthree=min(minthree,int(n3.min()))
    for j,i,k in np.argwhere(n4+n3==0):
        bad.append((o,hex(leaf[i]),hex(mid[j]),hex(leaf[k])))
print('physical-port-aware fixed point; leaf/middle minima',len(leaf),len(mid),
      'lower-bound triple/orders',sum(stats.values()),'histogram of extendible patterns',sorted(stats.items()),
      'minimum four-class patterns',minfour,'minimum three-class patterns',minthree,
      'failures',bad[:8],'total failures',len(bad),'seconds',round(time.monotonic()-t0,1),flush=True)
```
