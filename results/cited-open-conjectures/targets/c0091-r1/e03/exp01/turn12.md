```python
import itertools as I, time, base64, zlib
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4

t0=time.monotonic()
@lru_cache(None)
def norm(t):
    d={v:i for i,v in enumerate(dict.fromkeys(t))}
    return tuple(d[v] for v in t)
S={k:list(I.permutations(range(k),2)) for k in (4,5)}
U={k:sorted({norm(sum(t,())) for t in I.product(S[k],repeat=3)}) for k in S}
IX={k:{p:i for i,p in enumerate(U[k])} for k in S}
U2=sorted({norm(a+b) for a,b in I.product(S[4],repeat=2)})
PS=list(I.permutations(range(3)))
PM={(k,p):[IX[k][norm(tuple(z for j in p for z in s[2*j:2*j+2]))] for s in U[k]]
    for k in S for p in PS}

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
def colors(s,A,k):
    m=s.get_model()
    c=[next(a for a in range(k) if m[k*v+a]>0) for v in range(len(A))]
    assert all(c[v] not in {c[w] for w in row} and (len(row)==1 or len({c[w] for w in row})==2)
               for v,row in enumerate(A))
    return c

rep={}
def register(g,t):
    n=len(g); A=[sorted(g[v]) for v in range(n)]+[[u] for u in t]
    for j,u in enumerate(t): A[u].append(n+j)
    B=[v for j in range(3) for v in (n+j,t[j])]
    masks={}
    for k in S:
        with Glucose4(bootstrap_with=cnf(A,k)) as s:
            mask=0
            for i,p in enumerate(U[k]):
                if s.solve(assumptions=[1+k*v+a for v,a in zip(B,p)]):
                    c=colors(s,A,k); assert tuple(c[v] for v in B)==p
                    mask|=1<<i
            masks[k]=mask
    for p in PS:
        key=tuple(sum(1<<j for i,j in enumerate(PM[k,p]) if masks[k]>>i&1) for k in S)+(n==1,)
        rep.setdefault(key,(g,tuple(t[i] for i in p)))
register(nx.empty_graph(1),(0,0,0))
for gs in parents().values():
    for g in gs:
        aut=list(nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        for v in g:
            if any(f[v]<v for f in aut): continue
            h=g.copy(); h.remove_node(v)
            if nx.is_connected(h):
                h=nx.convert_node_labels_to_integers(h,ordering='sorted')
                register(h,tuple(sorted(v for v in h if h.degree(v)==2)))
assert len({(a,b) for a,b,_ in rep})==775
bare=next(a for a,b,one in rep if one)
print('bare vertex four mask',hex(bare),'paired seed signatures with bare flag',len(rep),flush=True)

def mins(seq):
    out=[]
    for a in sorted(set(seq),key=lambda q:(q.bit_count(),q)):
        if not any((a&b)==b for b in out): out.append(a)
    return out
def transform(a,T):
    b=0
    while a:
        z=a&-a; a-=z; b|=T[z.bit_length()-1]
    return b
Dec=[]
for j,h in I.product(range(3),[1,12,80]):
    T=[]
    for p in U[4]:
        a,b=p[2*j:2*j+2]
        T.append(sum(1<<i for i in {IX[4][norm(p[:2*j]+(e,c)+p[2*j+2:])]
                     for e,c in S[4] if h>>U2.index(norm((b,a,c,e)))&1}))
    Dec.append(T)
def matrices(rs):
    return {(e,c):np.array([[[bool(r>>IX[4][norm((e,c,x,y,w,z))]&1)
                              for z,w in S[4]] for x,y in S[4]] for r in rs],dtype=bool)
            for e,c in S[4]}
def pack(a):
    s=a.shape[:-2]; h=np.zeros(s+(24,),dtype=np.uint8)
    h[...,:18]=np.packbits(a.reshape(s+(144,)),axis=-1)
    return h.view(np.uint64)
A3=mins(a for a,b,_ in rep if b)
while True:
    decorated=mins(A3+[transform(a,T) for T in Dec for a in A3])
    if decorated!=A3: A3=decorated; continue
    T=matrices(A3); R=len(A3)
    tri=np.zeros((R,R,R,2),dtype=np.uint64)
    prods={s:pack(T[0,1][:,None]@t[None,:]) for s,t in T.items()}
    ends={s:pack(t.transpose(0,2,1)) for s,t in T.items()}
    for i,(_,__,c,d,e,f) in enumerate(U[4]):
        l,h=prods[c,d],ends[e,f]
        ok=np.logical_or.reduce([(l[:,:,None,j]&h[None,None,:,j])!=0 for j in range(3)])
        tri[...,i//64]|=ok.astype(np.uint64)<<np.uint64(i%64)
    ts={int(x)|(int(y)<<64) for x,y in np.unique(tri.reshape(-1,2),axis=0)}
    new=mins(set(A3)|ts)
    if new==A3: break
    A3=new
assert len(A3)==39
print('39 lower-bound masks',','.join(format(a,'x') for a in A3),flush=True)

O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
P=sorted((p for p in I.product(range(4),repeat=5) if all(p[i]!=p[i-1] for i in range(5))
          and norm(p)==p),key=lambda p:(-len(set(p)),p))
@lru_cache(None)
def leaf(k,e0,c0,e1,c1,x,y):
    return sum(1<<i for i in {IX[k][norm((e0,a,e1,b,x,y))] for a in c0 for b in c1})
@lru_cache(None)
def middle(k,e,cs,x,y,w,z):
    return sum(1<<i for i in {IX[k][norm((e,c,x,y,w,z))] for c in cs})
def boundary(k,o,p):
    E=[None]*5; C=[None]*5
    for i,j in enumerate(o):
        e=p[i]; a,b=p[i-1],p[(i+1)%5]; E[j]=e
        C[j]=tuple(c for c in range(k) if c!=e and (c!=a if a==b else c in (a,b)))
    return E,C
def templates(k,o,p):
    E,C=boundary(k,o,p)
    for (x,y),(z,w) in I.product(S[k],repeat=2):
        yield (leaf(k,E[0],C[0],E[1],C[1],y,x),
               middle(k,E[2],C[2],x,y,w,z),
               leaf(k,E[3],C[3],E[4],C[4],z,w))
def minimal_obstructions():
    bad=[]
    for o in O:
        ok=np.zeros((R,R,R),dtype=bool)
        for p in P:
            E,C=boundary(4,o,p)
            L=np.array([[bool(a&leaf(4,E[0],C[0],E[1],C[1],y,x)) for x,y in S[4]] for a in A3])
            H=np.logical_or.reduce([T[E[2],c] for c in C[2]])
            D=np.array([[bool(a&leaf(4,E[3],C[3],E[4],C[4],z,w)) for z,w in S[4]] for a in A3])
            ok|=(L[None,:,:]@H@D.T)
        for j,i,k in np.argwhere(~ok):
            bad.append((o,(A3[i],A3[j],A3[k])))
    return bad
def closed(o,sel):
    A=[]; t=[]
    for key in sel:
        g,ports=rep[key]; off=len(A)
        A.extend([[off+w for w in sorted(g[v])] for v in range(len(g))])
        t.append([off+w for w in ports])
    def join(v,w): A[v].append(w); A[w].append(v)
    join(t[0][2],t[1][1]); join(t[1][2],t[2][2])
    pts=(*t[0][:2],t[1][0],*t[2][:2]); n=len(A)
    assert len(set(pts))==5 and nx.is_connected(nx.Graph({i:row for i,row in enumerate(A)}))
    A.extend([[] for _ in range(5)])
    for i,j in enumerate(o):
        join(n+i,n+(i+1)%5); join(n+i,pts[j])
    assert all(len(set(row))==len(row)==3 and i not in row for i,row in enumerate(A))
    return [sorted(r) for r in A],n
def check(o,sel,rb):
    A,n=closed(o,sel)
    with Glucose4(bootstrap_with=cnf(A,5)) as s:
        ans=s.solve(assumptions=[5*(n+i)+i+1 for i in range(5)])
        assert ans==rb
        if ans: witness=colors(s,A,5)
    F=cnf(A,4)
    with Glucose4(bootstrap_with=F,with_proof=rb) as s:
        assert not s.solve()
        if rb:
            proof=s.get_proof()
            print('HIT adjacency',A,'five',witness,'unfixed four clauses',len(F),'DRAT lines',len(proof),flush=True)
            print('DRAT zlib/base64',base64.b64encode(zlib.compress(('\n'.join(proof)+'\n').encode())).decode(),flush=True)
            raise SystemExit
    return n+5

bad=minimal_obstructions()
assert len(bad)==4
for o,lo in bad:
    Q4=set(t for p in P for t in templates(4,o,p))
    Q5=set(templates(5,o,tuple(range(5))))
    ub=[]
    for j in range(3):
        forbidden=0
        for t in Q4:
            if all(lo[i]&t[i] for i in range(3) if i!=j): forbidden|=t[j]
        ub.append(((1<<74)-1)^forbidden)
        assert not (lo[j]&forbidden)
    choices=[[key for key in rep if key[1] and key[0]&lo[i]==lo[i] and key[0]&~ub[i]==0
              and (i==1 or not key[2])] for i in range(3)]
    including_bare=[sum(bool(b) and a&lo[i]==lo[i] and not a&~ub[i] for a,b,_ in rep) for i in range(3)]
    print('order',o,'minimum obstruction',tuple(hex(a) for a in lo),'individual upper bounds',
          tuple(hex(a) for a in ub),'seed choices including bare',including_bare,
          'distinct-terminal seed choices',list(map(len,choices)),flush=True)
    stats=Counter(); ex=None
    for sel in I.product(*choices):
        if any(all(key[0]&h for key,h in zip(sel,t)) for t in Q4): continue
        rb=any(all(key[1]&h for key,h in zip(sel,t)) for t in Q5)
        stats[rb]+=1
        if rb or ex is None:
            size=check(o,sel,rb); ex=(size,tuple((hex(a),hex(b)) for a,b,_ in sel))
    print('exact four-empty seed triples by rainbow feasibility',dict(stats),'first direct check',ex,flush=True)
print('elapsed',round(time.monotonic()-t0,1),flush=True)
```
