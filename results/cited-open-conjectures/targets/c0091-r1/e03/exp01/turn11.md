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
    d={a:i for i,a in enumerate(dict.fromkeys(t))}
    return tuple(d[a] for a in t)
U={n:sorted({norm(sum(p,())) for p in I.product(S,repeat=n)}) for n in (2,3)}
IX={n:{p:i for i,p in enumerate(U[n])} for n in U}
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

PM=[[IX[3][norm(tuple(a for j in p for a in s[2*j:2*j+2]))] for s in U[3]]
    for p in I.permutations(range(3))]
def register(g,t,seen):
    n=len(g); A=[sorted(g[v]) for v in range(n)]+[[u] for u in t]
    for j,u in enumerate(t): A[u].append(n+j)
    B=[v for j in range(3) for v in (n+j,t[j])]
    F=[]
    for v,row in enumerate(A):
        X=[1+4*v+a for a in K]; F.append(X)
        F.extend([-a,-b] for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend([-a,-(a+4*(w-v))] for a in X)
        if len(row)==1: continue
        u,w,z=[1+4*t for t in row]
        F.extend([-u-a,-w-a,-z-a] for a in K)
        F.extend([-u-a,-w-b,-z-c] for a,b,c in I.permutations(K,3))
    with Glucose4(bootstrap_with=F) as s:
        mask=sum(1<<i for i,p in enumerate(U[3]) if s.solve(assumptions=[1+4*v+a for v,a in zip(B,p)]))
    for perm in PM:
        seen.add(sum(1<<j for i,j in enumerate(perm) if mask>>i&1))
def minima(seq):
    out=[]
    for a in sorted(set(seq),key=lambda q:(q.bit_count(),q)):
        if not any((a&b)==b for b in out): out.append(a)
    return out

M=set(); register(nx.empty_graph(1),(0,0,0),M)
for gs in parents().values():
    for g in gs:
        aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        for v in g:
            if any(f[v]<v for f in aut): continue
            h=g.copy(); h.remove_node(v)
            if nx.is_connected(h):
                h=nx.convert_node_labels_to_integers(h,ordering='sorted')
                register(h,tuple(sorted(v for v in h if h.degree(v)==2)),M)
A3=minima(M-{0})
assert len(A3)==42
# The previous finite network closure has these lower bounds. Mask 80
# need not itself be a simple seed: using a subrelation is safe for covers.
A2=[1,12,80]

@lru_cache(None)
def decoration(j,h):
    T=[]
    for p in U[3]:
        a,b=p[2*j:2*j+2]; bits=0
        for e,c in S:
            if h>>IX[2][norm((b,a,c,e))]&1:
                bits|=1<<IX[3][norm(p[:2*j]+(e,c)+p[2*j+2:])]
        T.append(bits)
    return T
def transform(a,T):
    b=0
    while a:
        z=a&-a; a-=z
        b|=T[z.bit_length()-1]
    return b

def matrices(rs):
    # A directed internal cycle edge has (colour at tail, colour at head).
    # At a tile on the cycle, the two cut states are (x,y) and (z,w).
    return {(e,c):np.array([[[bool(r>>IX[3][norm((e,c,x,y,w,z))]&1)
                              for z,w in S] for x,y in S] for r in rs],dtype=bool)
            for e,c in S}
def pack(a):
    s=a.shape[:-2]
    h=np.zeros(s+(24,),dtype=np.uint8)
    h[...,:18]=np.packbits(a.reshape(s+(144,)),axis=-1)
    return h.view(np.uint64)
def wheels(rs):
    T=matrices(rs); r=len(rs)
    left=T[0,1]
    # Two tiles joined along two cuts yield a two-terminal network.
    double=np.zeros((r,r),dtype=np.uint8)
    for i,(a,b,c,d) in enumerate(U[2]):
        ok=(T[a,b][:,None,:,:]&T[d,c].transpose(0,2,1)[None,:,:,:]).any(axis=(-1,-2))
        double|=ok.astype(np.uint8)<<i
    ds=set(map(int,np.unique(double)))
    if 0 in ds:
        j,k=map(int,np.argwhere(double==0)[0])
        print('four-empty double from lower bounds',hex(rs[j]),hex(rs[k]),flush=True)
    # Three tiles arranged in a triangle yield another three-terminal tile.
    # tr(A B C)>0 iff the support of A B intersects the transpose of C.
    tri=np.zeros((r,r,r,2),dtype=np.uint64)
    prods={s:pack(left[:,None]@t[None,:]) for s,t in T.items()}
    ends={s:pack(t.transpose(0,2,1)) for s,t in T.items()}
    for i,(a,b,c,d,e,f) in enumerate(U[3]):
        assert (a,b)==(0,1)
        l,h=prods[c,d],ends[e,f]
        ok=np.zeros((r,r,r),dtype=bool)
        for j in range(3):
            ok|=(l[:,:,None,j]&h[None,None,:,j])!=0
        tri[...,i//64]|=ok.astype(np.uint64)<<np.uint64(i%64)
    ts={int(x)|(int(y)<<64) for x,y in np.unique(tri.reshape(-1,2),axis=0)}
    if 0 in ts:
        i,j,k=map(int,np.argwhere(~tri.any(axis=-1))[0])
        print('four-empty triangle from lower bounds',*(hex(rs[q]) for q in (i,j,k)),flush=True)
    return ds,ts

stable=False
for it in range(12):
    while True:
        new=minima(A3+[transform(a,decoration(j,h)) for a in A3 for j in range(3) for h in A2])
        if new==A3: break
        A3=new
    if 0 in A3 or len(A3)>128 or time.monotonic()-t0>195:
        print('closure paused before cycle product','two',A2,'three count',len(A3),'empty',0 in A3,flush=True)
        break
    ds,ts=wheels(A3)
    print('iteration',it,'two minima',A2,'decorated three minima',len(A3),
          'double outputs/minima',len(ds),minima(ds),'triangle outputs/minima',len(ts),len(minima(ts)),
          'elapsed',round(time.monotonic()-t0,1),flush=True)
    if 0 in ds or 0 in ts:
        print('empty lower bound is not a five-versus-four hit; keeping pre-product family for closure test',flush=True)
        break
    two,three=minima(set(A2)|ds),minima(set(A3)|ts)
    if A2==two and A3==three:
        stable=True
        break
    A2,A3=two,three

# Test five-terminal caps made from a path of three ordered three-poles.
# The two leaves expose two spokes each and the middle tile exposes one.
# Every such cap with five distinct ports is a deletion of an induced P3
# from a simple cubic parent. Check all 12 orders and all ten patterns.
if 0 not in A3 and len(A3)<=160:
    T=matrices(A3); R=len(A3)
    O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
    P=sorted((p for p in I.product(K,repeat=5) if all(p[i]!=p[i-1] for i in range(5))
              and norm(p)==p),key=lambda p:(-len(set(p)),p))
    assert len(O)==12 and len(P)==10
    @lru_cache(None)
    def leaf(e0,poss0,e1,poss1,left):
        ids=[]
        for x,y in S:
            e,c=(y,x) if left else (x,y)
            ids.append(sum(1<<IX[3][p] for p in {norm((e0,a,e1,b,e,c))
                       for a in poss0 for b in poss1}))
        return np.array([[bool(a&m) for m in ids] for a in A3],dtype=bool)
    stats=Counter(); worst=None
    for o in O:
        count=np.zeros((R,R,R),dtype=np.uint8)
        for p in P:
            E=[None]*5; C=[None]*5
            for i,j in enumerate(o):
                e=p[i]; a,b=p[i-1],p[(i+1)%5]
                E[j]=e
                C[j]=tuple(c for c in K if c!=e and (c!=a if a==b else c in (a,b)))
            L=leaf(E[0],C[0],E[1],C[1],True)
            H=np.logical_or.reduce([T[E[2],c] for c in C[2]])
            D=leaf(E[3],C[3],E[4],C[4],False)
            count+=(L[None,:,:]@H@D.T).astype(np.uint8)
        stats.update({i:int(z) for i,z in enumerate(np.bincount(count.ravel(),minlength=11))})
        low=int(count.min())
        if worst is None or low<worst[0]:
            j,i,k=map(int,np.argwhere(count==low)[0])
            worst=(low,o,tuple(hex(A3[q]) for q in (i,j,k)))
    print('triangle/double/port-decoration fixed point?',stable,
          'three minima',R,'path-cap ordered tests',sum(stats.values()),
          'histogram number of extending patterns',sorted(stats.items()),
          'worst (count, order, lower-bound masks)',worst,flush=True)
print('seconds',round(time.monotonic()-t0,1),flush=True)
```
