```python
import itertools as I, time
from functools import lru_cache
from collections import Counter, defaultdict
from operator import itemgetter
import numpy as np
import networkx as nx
from pysat.solvers import Glucose4

# Target the near miss: two end fragments with two distinct physical
# terminals each, and a middle fragment furnishing the fifth terminal.
# Increase the parent orders rather than assuming small-parent signatures
# continue to describe larger fragments.
start=time.monotonic()
K=range(4)
S=list(I.permutations(K,2))
@lru_cache(None)
def norm(t):
    d={a:i for i,a in enumerate(dict.fromkeys(t))}
    return tuple(d[a] for a in t)
U=sorted({norm(a+b+c) for a,b,c in I.product(S,repeat=3)})
IX={s:i for i,s in enumerate(U)}
assert len(U)==74
PS=list(I.permutations(range(3)))
PM=[[IX[norm(tuple(x for j in p for x in s[2*j:2*j+2]))] for s in U] for p in PS]

def kernels():
    level=[((0,0),(0,1),(1,1)),((0,1),)*3]
    yield 2,level
    for m in (4,6,8,10,12):
        a,b=m-2,m-1; buckets=defaultdict(list); out=[]
        def add(E):
            E=tuple(sorted((min(x,y),max(x,y)) for x,y in E))
            g=nx.MultiGraph(); g.add_edges_from(E)
            local={v:(g.number_of_edges(v,v),tuple(sorted(len(d) for d in g[v].values()))) for v in g}
            key=tuple(sorted(tuple(sorted((d,local[v]) for v,d in D.items()))
                             for _,D in nx.all_pairs_shortest_path_length(g)))
            if any(nx.is_isomorphic(g,h) for h in buckets[key]): return
            buckets[key].append(g); out.append(E)
        for E in level:
            for i,(u,v) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((u,a),(a,b),(a,b),(b,v)))
                add(R+((u,a),(v,a),(a,b),(b,b)))
                for j in range(i+1,len(E)):
                    x,y=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((u,a),(v,a),(x,b),(y,b),(a,b)))
        level=sorted(out)
        yield m,level

def placements(E):
    st={}; lo=[]; ties=[]
    for i,(u,v) in enumerate(E):
        st.setdefault((u,v),i)
        other=i>st[u,v]
        if other: ties.append((i-1,i))
        lo.append(2 if u==v else int(other))
    r=3-sum(lo)
    if r<0: return
    g=nx.MultiGraph(); g.add_edges_from(E)
    perms={tuple(st[tuple(sorted((f[u],f[v])))]+i-st[u,v] for i,(u,v) in enumerate(E))
           for f in nx.algorithms.isomorphism.MultiGraphMatcher(g,g).isomorphisms_iter()}
    perms.discard(tuple(range(len(E))))
    maps=[itemgetter(*p) for p in perms]
    for extra in I.combinations_with_replacement(range(len(E)),r):
        L=lo.copy()
        for i in extra: L[i]+=1
        if any(L[i]>L[j] for i,j in ties): continue
        L=tuple(L)
        if all(L<=f(L) for f in maps): yield L

def adj(m,E,L):
    A=[[] for _ in range(m+3)]; t=m
    for (u,v),d in zip(E,L):
        z=(u,*range(t,t+d),v); t+=d
        for a,b in zip(z,z[1:]): A[a].append(b); A[b].append(a)
    assert t==len(A) and all(v not in row and len(set(row))==len(row)==(3 if v<m else 2)
                             for v,row in enumerate(A))
    return A

def cnf(A,k):
    F=[]; nxt=k*len(A)
    for v,row in enumerate(A):
        X=list(range(k*v+1,k*(v+1)+1))
        F.append(X); F.extend((-a,-b) for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend((-a,-(a+k*(w-v))) for a in X)
        if len(row)==1: continue
        assert len(row)==3
        u,w,z=[1+k*t for t in row]
        F.extend((-u-c,-w-c,-z-c) for c in range(k))
        F.append((nxt+1,nxt+2,nxt+3))
        for a,b in ((u,w),(u,z),(w,z)):
            nxt+=1
            F.extend((-nxt,-a-c,b+c) for c in range(k))
    return F

@lru_cache(None)
def assumptions(B):
    return [[1+4*v+a for v,a in zip(B,p)] for p in U]
@lru_cache(None)
def variants(m):
    return tuple(sum(1<<j for i,j in enumerate(p) if m>>i&1) for p in PM)
records={}; totals=Counter(); samples={}
def register(A,t,tag):
    n=len(A); G=[r.copy() for r in A]+[[u] for u in t]
    for j,u in enumerate(t): G[u].append(n+j)
    B=tuple(v for j,u in enumerate(t) for v in (n+j,u))
    with Glucose4(bootstrap_with=cnf(G,4)) as s:
        s.add_clause([1+4*n]); s.add_clause([2+4*t[0]])
        M=sum(1<<i for i,ass in enumerate(assumptions(B)) if s.solve(assumptions=ass))
    if not M:
        with Glucose4(bootstrap_with=cnf(G,5)) as s:
            ok=s.solve()
        totals[n,'four-empty five-feasible' if ok else 'empty-both']+=1
        if not ok: return
    for p,h in zip(PS,variants(M)):
        if h not in records: records[h]=(tag,p)
        if n>1: samples.setdefault(h,(tag,p))
    totals[n,'retained']+=1

register([[]],(0,0,0),('bare',))
bare=next(iter(records))
register([[1,2],[0,2],[0,1]],(0,1,2),('triangle',))

def mins(seq):
    out=[]
    for a in sorted(set(seq),key=lambda q:(q.bit_count(),q)):
        if not any((a&b)==b for b in out): out.append(a)
    return out
O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
P=sorted((p for p in I.product(K,repeat=5) if all(p[i]!=p[i-1] for i in range(5))
          and norm(p)==p),key=lambda p:(-len(set(p)),p))
assert len(O)==12 and len(P)==10
def census(tag):
    L=mins(samples); M=mins(records)
    print(tag,'ordered masks',len(records),'leaf/middle minima',len(L),len(M),flush=True)
    mid={(e,c):np.array([[[bool(r>>IX[norm((e,c,x,y,w,z))]&1) for z,w in S]
                          for x,y in S] for r in M],dtype=bool) for e,c in S}
    @lru_cache(None)
    def end(e0,c0,e1,c1,left):
        v=[]
        for x,y in S:
            e,c=(y,x) if left else (x,y)
            v.append(sum(1<<i for i in {IX[norm((e0,a,e1,b,e,c))] for a in c0 for b in c1}))
        return np.array([[bool(a&m) for m in v] for a in L],dtype=bool)
    stats=Counter(); bad=[]; min3=5; min4=5
    for o in O:
        c4=np.zeros((len(M),len(L),len(L)),dtype=np.uint8); c3=c4.copy()
        for p in P:
            E=[None]*5; C=[None]*5
            for i,j in enumerate(o):
                e=p[i]; a,b=p[i-1],p[(i+1)%5]; E[j]=e
                C[j]=tuple(c for c in K if c!=e and (c!=a if a==b else c in (a,b)))
            a=end(E[0],C[0],E[1],C[1],True)
            b=np.logical_or.reduce([mid[E[2],c] for c in C[2]])
            c=end(E[3],C[3],E[4],C[4],False)
            h=c4 if len(set(p))==4 else c3
            h+=(a[None,:,:]@b@c.T).astype(np.uint8)
        min3=min(min3,int(c3.min())); min4=min(min4,int(c4.min()))
        stats.update({i:int(z) for i,z in enumerate(np.bincount((c3+c4).ravel(),minlength=11))})
        for j,i,k in np.argwhere(c3+c4==0):
            if len(bad)<4:
                h=(L[i],M[j],L[k])
                bad.append((o,tuple(hex(a) for a in h),(samples[h[0]],records[h[1]],samples[h[2]])))
    print('all 12 orders, minimum four-/three-class extensions',min4,min3,'hist',sorted(stats.items()),
          'first four-empty designs',bad,'seconds',round(time.monotonic()-start,1),flush=True)

for m,es in kernels():
    print('kernel vertices',m,'types',len(es),'seconds',round(time.monotonic()-start,1),flush=True)
    num=0; last=-1
    for j,E in enumerate(es):
        if time.monotonic()-start>252:
            print('partial level: complete kernel indices 0 through',last,'of',len(es),
                  'ordered lexicographically by kernel edge tuple',flush=True)
            break
        for L in placements(E):
            register(adj(m,E,L),tuple(range(m,m+3)),(E,L))
            num+=1
        last=j
    print('parent order',m+4,'real three-port types',num,'status counts',
          {k:z for (n,k),z in totals.items() if n==m+3},flush=True)
    if m in (2,4,6,8): assert num=={2:2,4:10,6:63,8:482}[m]
    if m>=8: census(('complete' if last==len(es)-1 else 'partial',m+4))
    if last<len(es)-1: break
```

