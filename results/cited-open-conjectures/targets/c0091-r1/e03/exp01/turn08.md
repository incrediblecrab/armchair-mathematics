```python
import itertools as I, time
from functools import lru_cache
from collections import defaultdict, Counter
import networkx as nx
import numpy as np
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

t0=time.monotonic()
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

@lru_cache(None)
def norm(t):
    d={a:i for i,a in enumerate(dict.fromkeys(t))}
    return tuple(d[a] for a in t)
pal=range(4)
S=list(I.permutations(pal,2))
U={d:sorted({norm(sum(t,())) for t in I.product(S,repeat=d)}) for d in (2,3)}
IX={d:{p:i for i,p in enumerate(U[d])} for d in U}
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
def signature(g,t,d):
    n=len(g); A=[sorted(g[v]) for v in range(n)]+[[u] for u in t]
    for j,u in enumerate(t): A[u].append(n+j)
    B=(n,t[0],t[1],n+1) if d==2 else tuple(v for j in range(3) for v in (n+j,t[j]))
    mask=0
    with Glucose4(bootstrap_with=cnf(A,4)) as s:
        for i,p in enumerate(U[d]):
            if s.solve(assumptions=[1+4*v+a for v,a in zip(B,p)]):
                M=s.get_model()
                c=[next(a for a in pal if M[4*v+a]>0) for v in range(len(A))]
                assert tuple(c[v] for v in B)==p and all(
                    c[v] not in {c[w] for w in row} and (len(row)==1 or len({c[w] for w in row})==2)
                    for v,row in enumerate(A))
                mask|=1<<i
    return mask

def minima(seq):
    out=[]
    for a in sorted(set(seq),key=lambda q:(q.bit_count(),q)):
        if not any((a&b)==b for b in out): out.append(a)
    return out

M2={1}; M3=set()
PM=[[IX[3][norm(tuple(a for j in p for a in s[2*j:2*j+2]))] for s in U[3]]
    for p in I.permutations(range(3))]
def register(g,t):
    m=signature(g,t,3)
    for perm in PM:
        M3.add(sum(1<<j for i,j in enumerate(perm) if m>>i&1))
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
        for a,b in g.edges():
            e=tuple(sorted((a,b)))
            if any(tuple(sorted((f[a],f[b])))<e for f in aut): continue
            h=g.copy(); h.remove_edge(a,b)
            if nx.is_connected(h):
                m=signature(h,(a,b),2); M2.add(m)
                M2.add(sum(1<<IX[2][norm(p[::-1])] for i,p in enumerate(U[2]) if m>>i&1))

# Compute the actual nonempty four-colour two-pole minima after series/parallel
# closure. Track whether the network is bare, to exclude parallel bare edges.
wire=(1,False)
nets={wire}|{(m,True) for m in M2 if m!=1}
ser=[[0]*7 for _ in range(7)]; par=[[0]*7 for _ in range(7)]
for q,(a,b,c,d) in enumerate(U[2]):
    for x,y in S:
        ser[IX[2][norm((a,b,x,y))]][IX[2][norm((x,y,c,d))]]|=1<<q
    for x,y,z,w in I.product(pal,repeat=4):
        if b in (x,z) or c in (y,w) or len({a,x,z})!=2 or len({d,y,w})!=2: continue
        par[IX[2][norm((b,x,y,c))]][IX[2][norm((b,z,w,c))]]|=1<<q
# Check also the enlarged closure allowing a nonbare identity, whether or not
# needed; this can only make a universal four-colour result stronger.
nets.add((1,True))
while True:
    old=list(nets)
    for (a,ga),(b,gb) in I.product(old,repeat=2):
        for op,tab in enumerate((ser,par)):
            if op and not (ga or gb): continue
            m=0
            for i,j in I.product(range(7),repeat=2):
                if a>>i&1 and b>>j&1: m|=tab[i][j]
            nets.add((m,bool(ga or gb or op)))
    if len(nets)==len(old): break
atoms=minima(m for m,_ in nets if m)
core=minima(a for a in M3 if a)
print('two-pole minimal nonempty masks',atoms,'three-pole distinct/minimal nonempty relations',
      len(M3-{0}),len(core),'elapsed',round(time.monotonic()-t0,1),flush=True)

# Decorate any port of any three-pole by any series/parallel network.
# In a four-colour witness one may restrict a nonempty edge network to
# any minimal relation it contains. The same monotonicity applies to cores.
tr={}
for j in range(3):
    for h in atoms:
        T=[]
        for p in U[3]:
            a,b=p[2*j:2*j+2]; bits=0
            for e,c in S:
                if h>>IX[2][norm((b,a,c,e))]&1:
                    bits|=1<<IX[3][norm(p[:2*j]+(e,c)+p[2*j+2:])]
            T.append(bits)
        tr[j,h]=T
def transform(a,T):
    b=0
    while a:
        z=a&-a; a-=z
        b|=T[z.bit_length()-1]
    return b
ss=core
while True:
    new=minima(ss+[transform(a,T) for T in tr.values() for a in ss])
    assert 0 not in new
    if set(new)==set(ss): break
    ss=new
    print('port-decoration antichain size',len(ss),flush=True)
print('fixed point: decorated minima',len(ss),'four-state sizes',sorted(Counter(a.bit_count() for a in ss).items()),flush=True)
assert all(any((b&transform(a,T))==b for b in ss) for a in ss for T in tr.values())

# A direct proof of four-colourability for all nonempty choices is stronger
# than a conditional rainbow test. A failed universal check is NOT a hit.
# The spokes may be decorated as well: absorb each spoke network, and each
# outgoing ring edge network, into the corresponding tile's ports.
P=sorted((p for p in I.product(pal,repeat=5) if all(p[i]!=p[i-1] for i in range(5))
          and norm(p)==p),key=lambda p:(-len(set(p)),p))
ORD=[(0,1,2,3,4),(0,1,2,4,3),(0,1,3,4,2),(0,2,4,1,3)]
assert len(P)==10
R=len(ss); ALL=(1<<R)-1
BAS=[sum(1<<r for r,a in enumerate(ss) if a>>i&1) for i in range(74)]
@lru_cache(None)
def mat(e,a,b):
    H=[]
    for x,y in S:
        row=[]
        for z,w in S:
            M=0
            for c in pal:
                if c!=e and (c!=a if a==b else c in (a,b)):
                    M|=BAS[IX[3][norm((x,y,w,z,e,c))]]
            row.append(M)
        H.append(row)
    return H
def run(o):
    H=[[mat(p[i],p[i-1],p[(i+1)%5]) for i in (o.index(j) for j in range(5))] for p in P]
    sets=sorted({M for pi in H for pos in pi for row in pos for M in row})
    ids={M:i for i,M in enumerate(sets)}
    ix=np.array([[[[ids[M] for M in row] for row in pos] for pos in pi] for pi in H])
    weights=np.array([[np.log(M.bit_count()) if M>>r&1 else -np.inf for M in sets] for r in range(R)])
    pool=IDPool()
    with Glucose4() as s:
        X=[[pool.id(('tile',j,r)) for r in range(R)] for j in range(5)]
        for row in X:
            s.append_formula(CardEnc.equals(row,bound=1,vpool=pool,encoding=EncType.seqcounter).clauses)
        @lru_cache(None)
        def support(j,M):
            z=pool.id(('support',j,M))
            m,y=(ALL^M,-z) if M.bit_count()>R//2 else (M,z)
            lits=[X[j][r] for r in range(R) if m>>r&1]
            for v in lits: s.add_clause([-v,y])
            s.add_clause([-y]+lits)
            return z
        rounds=blocks=0; end=time.monotonic()+52
        while time.monotonic()<end:
            s.conf_budget(3000); ans=s.solve_limited()
            if ans is None: continue
            if not ans:
                print(o,'UNCONDITIONAL COVER complete; design tuples',rounds,'rectangles',blocks,
                      'conflicts',s.accum_stats()['conflicts'],flush=True)
                return
            positive=set(v for v in s.get_model() if v>0)
            sel=[next(i for i,v in enumerate(row) if v in positive) for row in X]
            W=[weights[r,ix[:,j]] for j,r in enumerate(sel)]
            dp=W[0]; back=[]
            for j in range(1,5):
                step=dp[:,:,:,None]+W[j][:,None,:,:]
                back.append(step.argmax(axis=2)); dp=step.max(axis=2)
            diag=np.diagonal(dp,axis1=1,axis2=2)
            rounds+=1; any4=False
            for pi,p in enumerate(P):
                u=int(diag[pi].argmax())
                if not np.isfinite(diag[pi,u]): continue
                any4=True; cut=[u]*6
                for j in (4,3,2,1): cut[j]=int(back[j-1][pi,u,cut[j+1]])
                rect=[H[pi][j][cut[j]][cut[j+1]] for j in range(5)]
                assert all(M>>r&1 for M,r in zip(rect,sel))
                s.add_clause([-support(j,M) for j,M in enumerate(rect) if M!=ALL])
                blocks+=1
            if not any4:
                print(o,'unconditional obstruction (NOT a counterexample): four masks',
                      [hex(ss[r]) for r in sel],'rounds',rounds,'rectangles',blocks,flush=True)
                return
        print(o,'unresolved unconditional check; tuples',rounds,'rectangles',blocks,flush=True)
for o in ORD: run(o)
print('elapsed',round(time.monotonic()-t0,1),flush=True)
```
