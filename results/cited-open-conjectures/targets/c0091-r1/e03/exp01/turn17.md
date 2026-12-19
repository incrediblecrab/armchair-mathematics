```python
import itertools as I, time, base64, zlib
from collections import Counter, defaultdict
from operator import itemgetter
import networkx as nx
from pysat.solvers import Glucose4

t0=time.monotonic()
def kernels():
    level=[((0,0),(0,1),(1,1)),((0,1),)*3]
    yield 2,level
    for m in (4,6,8,10):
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
        level=sorted(out); yield m,level

def placements(E):
    st={}; lo=[]; ties=[]
    for i,(u,v) in enumerate(E):
        st.setdefault((u,v),i)
        other=i>st[u,v]
        if other: ties.append((i-1,i))
        lo.append(2 if u==v else int(other))
    r=5-sum(lo)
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

def graph(m,E,L):
    A=[[] for _ in range(m+5)]; t=m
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
        if len(row)==3:
            u,w,z=[1+k*b for b in row]
            F.extend((-u-c,-w-c,-z-c) for c in range(k))
            F.append((nxt+1,nxt+2,nxt+3))
            for a,b in ((u,w),(u,z),(w,z)):
                nxt+=1
                F.extend((-nxt,-a-c,b+c) for c in range(k))
    return F

def unrestricted(A):
    # A true pair variable means equal colours. Transitivity makes equality
    # an equivalence relation, so there is no palette cutoff. On a triple of
    # neighbours exactly one true pair is precisely the paper's condition.
    n=len(A)
    ids={p:i for i,p in enumerate(I.combinations(range(n),2),1)}
    def eq(a,b): return ids[min(a,b),max(a,b)]
    F=[]
    for a,b,c in I.combinations(range(n),3):
        x,y,z=eq(a,b),eq(b,c),eq(a,c)
        F.extend(((-x,-y,z),(-y,-z,x),(-z,-x,y)))
    for v,row in enumerate(A):
        F.extend((-eq(v,w),) for w in row if w>v)
        if len(row)==3:
            q=[eq(u,w) for u,w in I.combinations(row,2)]
            F.append(q); F.extend((-a,-b) for a,b in I.combinations(q,2))
    with Glucose4(bootstrap_with=F) as s:
        if not s.solve(): return None
        M=set(v for v in s.get_model() if v>0)
        g=nx.Graph(); g.add_nodes_from(range(n)); g.add_edges_from(p for p,v in ids.items() if v in M)
        c=[None]*n
        for a,vs in enumerate(nx.connected_components(g)):
            for v in vs: c[v]=a
        assert all(c[v] not in {c[w] for w in row} and (len(row)!=3 or len({c[w] for w in row})==2)
                   for v,row in enumerate(A))
        return c

def sub(A,vs):
    ids={v:i for i,v in enumerate(vs)}
    return [[ids[w] for w in A[v] if w in ids] for v in vs]
def core(A):
    # Keep only vertices whose joint induced constraints are necessary.
    vs=list(range(len(A)))
    for v in vs.copy():
        other=[w for w in vs if w!=v]
        if unrestricted(sub(A,other)) is None: vs=other
    h=sub(A,vs)
    for i in range(len(h)): assert unrestricted(sub(h,[v for v in range(len(h)) if v!=i])) is not None
    return h
def nxg(A): return nx.Graph({v:r for v,r in enumerate(A)})
def keycore(A):
    h=nxg(core(A))
    for j,k in enumerate(cores):
        if nx.is_isomorphic(h,k): return j
    cores.append(h); j=len(cores)-1
    print('vertex-minimal unrestricted-impossible induced constraint graph',j,
          'adjacency', [sorted(h[v]) for v in h],flush=True)
    return j

cores=[]
def open4(A):
    k=4
    with Glucose4(bootstrap_with=cnf(A,k)) as s:
        return s.solve(assumptions=[1,2+4*A[0][0]])
summary={}
for m,es in kernels():
    if m<8: continue
    stat=Counter()
    for E in es:
        for L in placements(E):
            A=graph(m,E,L)
            if open4(A): stat['open four feasible']+=1; continue
            c=unrestricted(A)
            if c is not None:
                stat['unrestricted feasible, open four empty']+=1
                if stat['unrestricted feasible, open four empty']==1: print('open candidate only',A,c,flush=True)
            else:
                stat['unrestricted impossible, core '+str(keycore(A))]+=1
    summary[m+5]=stat
    print('cap order',m+5,'open results',dict(stat),'seconds',round(time.monotonic()-t0,1),flush=True)

E=tuple(I.combinations(range(4),2)); L=(0,1,1,1,1,1)
A=graph(4,E,L)
O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
P=sorted((p for p in I.product(range(4),repeat=5) if all(p[i]!=p[i-1] for i in range(5))
          and tuple(dict.fromkeys(p))==tuple(range(len(set(p))))),key=lambda p:(-len(set(p)),p))
stat=Counter()
for o in O:
    G=[r.copy() for r in A]+[[] for _ in range(5)]
    def join(v,w): G[v].append(w); G[w].append(v)
    for j,h in enumerate(o):
        join(9+j,4+h); join(9+j,9+(j+1)%5)
    F=cnf(G,4)
    with Glucose4(bootstrap_with=F) as s:
        f=s.solve()
        mask=sum(1<<i for i,p in enumerate(P) if s.solve(assumptions=[1+4*(9+j)+a for j,a in enumerate(p)]))
        assert bool(mask)==f
    with Glucose4(bootstrap_with=cnf(G,5)) as s:
        rb=s.solve(assumptions=[1+5*(9+j)+j for j in range(5)])
    c=unrestricted(G)
    stat[f,rb,c is not None]+=1
    if not f:
        print('exceptional zero-rung order',o,'full four-pattern mask',mask,'rainbow five',rb,
              'unrestricted colouring',c,'UNSAT core id',keycore(G) if c is None else None,flush=True)
        if c is not None:
            with Glucose4(bootstrap_with=F,with_proof=True) as s:
                assert not s.solve()
                pf=s.get_proof()
            print('COUNTEREXAMPLE sorted adjacency',[sorted(r) for r in G],'witness',c,
                  'four clauses',len(F),'DRAT lines',len(pf),'DRAT zlib/base64',
                  base64.b64encode(zlib.compress(('\n'.join(pf)+'\n').encode())).decode(),flush=True)
print('exceptional seed, twelve orders (four,rainbow five,unrestricted)',dict(stat),
      'seconds',round(time.monotonic()-t0,1),flush=True)
```
