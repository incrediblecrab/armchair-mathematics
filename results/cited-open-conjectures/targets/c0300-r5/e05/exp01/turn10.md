```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, lcm
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix, hstack, vstack
import sympy as sp

codes = [
    'IqMAHGQAW','Gr`HOk','Kl_GICW@GCcH','Kr?GHCXQ?GoP',
    'Ml_GGD@E?G_P?PGG_','Ml_IG_@?GQcC@C?`_','Ml`G?C@CgA?PAIH@?',
    'Ml`G_C@?hA?CAD@B?','Mr?GGC`EIO?`?`_O_','Ohe?IC?GG@?JCG?a??WW@',
    'Ol_GGC@OGo?`?`?O_CH?`','Ol_IG_@?GAcC?CAA__OCH',
    'Ol_IG_@?GAcO?H?C@@GGE','Ol`G?C@CgA?@?`?I@?hGC',
    'Ol`G?C@CgA?P?I?@@?XGA','Ol`G_C@?hA?C?D?@@?WGQ',
    'Or?GGC@AIO?`?`_OcC?_`','Or?GGC@GGoh?@@?__GK@@',
    'Or?GGC`EI??@@@AAoG?CH','Or?GGC`EIO?@@@?@OGGCE',
    'Or?GHCHO??`@?D@AOOG`C']
parents = [nx.from_graph6_bytes(s.encode()) for s in codes]
G = nx.Graph()
for i in range(12):
    G.add_edges_from([(i,(i+1)%12),(i,12+i),(12+i,12+(i+2)%12)])
parents.append(G)
seven = {(4,0,1),(13,6,7),(13,6,12),(13,7,10),(13,12,15),
         (14,4,14),(15,10,15),(17,0,1),(17,2,3)}
patches, layout, bound, autos, boundary = {}, [], {}, {}, {}
for pid,G in enumerate(parents):
    ok,E=nx.check_planarity(G)
    assert ok
    ga=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    def after(a,b):
        s=list(E.neighbors_cw_order(a))
        j=s.index(b)
        return s[j+1:]+s[:j]
    for u,v in sorted(tuple(sorted(e)) for e in G.edges):
        if (u,v)!=min(tuple(sorted((f[u],f[v]))) for f in ga): continue
        d=(pid,u,v)
        V=sorted(set(G)-{u,v})
        H=nx.relabel_nodes(G.subgraph(V),dict(zip(V,range(len(V)))),copy=True)
        patches[d]=H
        bd=boundary[d]=tuple(V.index(x) for x in after(u,v)+after(v,u))
        fs=autos[d]=list(nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
        bound[d]=F(1,2) if nx.is_bipartite(H) else F(3,7) if d in seven else F(2,5)
        ts=set()
        for s in (bd,bd[::-1]):
            for i in range(4):
                a,b,c,e=s[i:]+s[:i]
                ts.add(min(tuple(f[x] for x in (a,b,e,c)) for f in fs))
        layout.extend((d,t) for t in sorted(ts))
assert len(layout)==775

colors=list(combinations(range(5),2))
ren=[tuple(colors.index(tuple(sorted((p[i],p[j])))) for i,j in colors)
     for p in permutations(range(5))]
orb={}
for t in product(range(10),repeat=4):
    if t not in orb:
        for p in ren: orb[tuple(p[x] for x in t)]=t
rep=sorted(set(orb.values()))
disj=[set(a).isdisjoint(b) for a,b in product(colors,repeat=2)]
prev=[[a*10+b for a,b in product(range(10),repeat=2) if disj[10*a+x] and disj[10*b+y]]
      for x,y in product(range(10),repeat=2)]
starts=[next(i for i in range(100) if len(set(colors[i//10])&set(colors[i%10]))==j)
        for j in range(3)]

@cache
def profiles(d):
    H=patches[d]
    x=lambda v,c: 1+5*v+c
    good=set()
    with Solver(name='g4') as sat:
        for v in H:
            for c in combinations(range(5),4): sat.add_clause([x(v,i) for i in c])
            for c in combinations(range(5),3): sat.add_clause([-x(v,i) for i in c])
        for a,b in H.edges:
            for i in range(5): sat.add_clause([-x(a,i),-x(b,i)])
        for p in rep:
            if sat.solve(assumptions=[x(v,i) for v,c in zip(boundary[d],p) for i in colors[c]]):
                model=set(sat.get_model())
                s={v:sum(1<<i for i in range(5) if x(v,i) in model) for v in H}
                assert all(z.bit_count()==2 for z in s.values())
                assert all(not(s[a]&s[b]) for a,b in H.edges)
                assert all(s[v]==sum(1<<i for i in colors[c]) for v,c in zip(boundary[d],p))
                good.add(p)
    return [t for t,r in orb.items() if r in good]

Ts=[]
typeid={}
typ={}
for dt in layout:
    d,t=dt
    ix=[boundary[d].index(v) for v in t]
    left=[0]*100
    for s in profiles(d):
        a,b,c,e=(s[j] for j in ix)
        left[10*a+b]|=1<<(10*c+e)
    T=[0]*100
    for i,bits in enumerate(left):
        for j in prev[i]: T[j]|=bits
    T=tuple(T)
    if T not in typeid:
        typeid[T]=len(Ts); Ts.append(T)
    typ[dt]=typeid[T]

def advance(bits,T):
    out=0
    while bits:
        b=bits&-bits; bits-=b
        out|=T[b.bit_length()-1]
    return out

@cache
def failed(i,j):
    # A closed one-motif walk already certifies every repetition.
    for a in starts:
        if advance(Ts[i][a],Ts[j])>>a&1: return ()
    ok=set()
    for a in starts:
        z=1<<a
        for k in range(1,8):
            z=advance(advance(z,Ts[i]),Ts[j])
            if not z: break
            if (z>>a)&1: ok.add(k)
    return tuple(k for k in (3,5,7) if k not in ok)

@cache
def transform(dt,f,r):
    d,t=dt
    if f: t=(t[1],t[0],t[3],t[2])
    if r: t=t[2:]+t[:2]
    return d,min(tuple(g[x] for x in t) for g in autos[d])
def key(a,b):
    return min(tuple(sorted((transform(a,f,r),transform(b,f,r))))
               for f,r in product(range(2),repeat=2))

todo=defaultdict(Counter)
for i,a in enumerate(layout):
    for b in layout[i:]:
        if min(bound[a[0]],bound[b[0]])!=F(2,5): continue
        ks=failed(*sorted((typ[a],typ[b])))
        if ks:
            pair=key(a,b)
            for k in ks: todo[pair][k]+=1
print("unresolved 5:2 pairs, groups, multiplicities:",
      len(todo), [(k,sum(c[k] for c in todo.values())) for k in (3,5,7)],flush=True)
print("parent pairs among failures:",
      sorted(Counter({ij:sum(c[3] for (a,b),c in todo.items() if (a[0][0],b[0][0])==ij)
                      for ij in {(a[0][0],b[0][0]) for a,b in todo}}).items()),flush=True)
assert [sum(c[k] for c in todo.values()) for k in (3,5,7)]==[1384,1352,1352]

def intvec(xs):
    a=[F(float(x)).limit_denominator(10**7) for x in xs]
    den=lcm(*(x.denominator for x in a))
    W=[int(v*den) for v in a]
    g=gcd(*W)
    assert g>0 and min(W)>=0
    return tuple(v//g for v in W)

@cache
def raw(d):
    H=patches[d]; bd=boundary[d]
    rows=[]
    for m in range(16):
        S=[v for i,v in enumerate(bd) if m>>i&1]
        if any(H.has_edge(a,b) for a,b in combinations(S,2)): continue
        free=set(H)-set(bd)
        for v in S: free.difference_update(H[v])
        cs=nx.find_cliques(nx.complement(H.subgraph(free))) if free else [()]
        for c in cs:
            s=tuple(S)+tuple(c)
            assert all(not H.has_edge(a,b) for a,b in combinations(s,2))
            rows.append((m,s))
    return rows

@cache
def local(dt):
    d,t=dt
    ix=[boundary[d].index(v) for v in t]
    perm=[sum(((m>>i)&1)<<j for j,i in enumerate(ix)) for m in range(16)]
    return [(perm[m],s) for m,s in raw(d)]

def sparse(entries,shape):
    r,c,v=zip(*entries)
    return coo_matrix((np.array(v,dtype=np.int64),(r,c)),shape=shape).tocsc()

def flow(pair,k):
    blocks=[local(dt) for dt in pair]
    masks=[sorted({m for m,s in block}) for block in blocks]
    sizes=[len(patches[d]) for d,t in pair]
    children={1:(-1,-2)}
    def split(h):
        if h not in children:
            a=h//2; split(a); split(h-a); children[h]=(a,h-a)
    split(k)
    @cache
    def prod(h,p,r):
        if h<0: return tuple(m for m in masks[-h-1] if m>>2==r and not(p&m&3))
        a,b=children[h]
        return tuple(j for j in range(4) if prod(a,p,j) and prod(b,j,r))
    index={('total',):0}; ee=[]; uu=[]; nc=0
    def col(items,vs=()):
        nonlocal nc
        for name,val in items:
            if name not in index: index[name]=len(index)
            ee.append((index[name],nc,val))
        uu.extend((v,nc,-1) for v in vs)
        nc+=1
    @cache
    def expand(h,p,r):
        node=(h,p,r)
        for j in prod(h,p,r):
            if h<0: col([(node,1),(('mask',-h-1,j),-1)])
            else:
                a,b=children[h]
                col([(node,1),((a,p,j),-1),((b,j,r),-1)])
                expand(a,p,j); expand(b,j,r)
    for p in range(4):
        if prod(k,p,p):
            col([(('total',),1),((k,p,p),-1)])
            expand(k,p,p)
    for j,block in enumerate(blocks):
        for m,s in block:
            name=('mask',j,m)
            if name in index: col([(name,1)],(v+j*sizes[0] for v in s))
    return sparse(ee,(len(index),nc)),sparse(uu,(sum(sizes),nc))

@cache
def table(dt,W):
    T={}
    for m,S in local(dt):
        z=sum(W[v] for v in S)
        for p in range(4):
            if not(p&m&3):
                key=p,m>>2
                T[key]=max(T.get(key,-1),z)
    return T
def weighted(pair,k,W):
    n=len(patches[pair[0][0]])
    tabs=[table(pair[0],W[:n]),table(pair[1],W[n:])]
    dp={(a,a):0 for a in range(4)}
    for T in tabs*k:
        nxt={}
        for (start,p),val in dp.items():
            for r in range(4):
                if (p,r) in T:
                    j=start,r
                    nxt[j]=max(nxt.get(j,-1),val+T[p,r])
        dp=nxt
    return max(v for (s,r),v in dp.items() if s==r)

def certificate(E,U,q,k,x):
    ix=np.flatnonzero(x>1e-11)
    D=vstack([E[:,ix],U[:,ix]*q.denominator]).toarray().astype(np.int64)
    R=E.shape[0]
    b=np.r_[1,np.zeros(R-1,np.int64),np.full(U.shape[0],-k*q.numerator,np.int64)]
    def verified(y):
        if not y or min(y)<0: return False
        den=lcm(*(v.denominator for v in y))
        z=D.astype(object)@np.array([int(a*den) for a in y],dtype=object)
        return all(z[i]==int(b[i])*den for i in range(R)) and all(
            z[i]<=int(b[i])*den for i in range(R,len(b)))
    for lim in (10000,10**6,10**8):
        if verified([F(float(a)).limit_denominator(lim) for a in x[ix]]): return True
    active=np.r_[np.arange(R),R+np.flatnonzero(np.abs(D[R:]@x[ix]-b[R:])<1e-7)]
    if len(active)<len(ix): return False
    piv=qr(D[active].T.astype(float),pivoting=True,mode='economic')[2][:len(ix)]
    sel=active[piv]
    A=sp.Matrix(D[sel].tolist()).to_DM()
    bb=sp.Matrix([int(b[i]) for i in sel]).to_DM().convert_to(A.domain)
    if not A.det(): return False
    num,den=A.solve_den(bb)
    return verified([F(int(v),int(den)) for v in num.to_Matrix()])

def optimize(pair,k):
    E,U=flow(pair,k)
    n,N=U.shape
    lp=linprog(np.r_[np.zeros(N),-1],A_eq=hstack([E,csc_matrix((E.shape[0],1))]),
               b_eq=np.r_[1,np.zeros(E.shape[0]-1)],
               A_ub=hstack([U,csc_matrix(np.full((n,1),k))]),b_ub=np.zeros(n),
               method='highs-ds')
    assert lp.success
    W=intvec(-lp.ineqlin.marginals)
    q=F(weighted(pair,k,W),k*sum(W))
    assert abs(float(q)-lp.x[-1])<1e-8 and certificate(E,U,q,k,lp.x[:-1]),(pair,k,q)
    return q,W

def confirm(pair,k,W):
    seq=pair*k
    off=np.cumsum([0]+[len(patches[d]) for d,t in seq]).tolist()
    G=nx.Graph()
    G.add_nodes_from(range(off[-1]))
    for j,(d,t) in enumerate(seq):
        G.add_edges_from((off[j]+a,off[j]+b) for a,b in patches[d].edges)
        h=(j+1)%len(seq)
        for i in range(2): G.add_edge(off[j]+t[2+i],off[h]+seq[h][1][i])
    assert nx.check_planarity(G)[0] and all(x==3 for _,x in G.degree)
    assert not any(nx.triangles(G).values())
    w=W*k; adj=[sum(1<<j for j in G[i]) for i in G]
    @cache
    def mw(S):
        if not S: return 0
        C=P=S&-S
        while P:
            b=P&-P; P-=b
            more=adj[b.bit_length()-1]&S&~C; C|=more; P|=more
        if C!=S: return mw(C)+mw(S^C)
        v=max((i for i in G if S>>i&1),key=lambda i:(adj[i]&S).bit_count())
        R=S^(1<<v)
        return max(mw(R),w[v]+mw(R&~adj[v]))
    z=mw(sum(1<<i for i,a in enumerate(w) if a))
    assert z==weighted(pair,k,W) and 8*z<3*sum(w)
    print("COUNTEREXAMPLE:",sorted(G.edges()),w,z,flush=True)
    raise SystemExit

hist=Counter(); sources=Counter(); examples={}; groups_done=0
start=monotonic()
for pair,mults in sorted(todo.items(),key=lambda z:(-sum(z[1].values()),z[0])):
    q0,W0=optimize(pair,1)
    for k,mult in mults.items():
        ub=F(weighted(pair,k,W0),k*sum(W0))
        if min(ub,F(2,5))==q0:
            q,W=q0,W0
            sources['lift']+=mult
        else:
            q,W=optimize(pair,k)
            sources['closed LP']+=mult
        hist[k,str(q)]+=mult
        examples.setdefault(str(q),(pair,k,W))
        if q<F(3,8): confirm(pair,k,W)
    groups_done+=1
    if groups_done%100==0: print("finished",groups_done,"of",len(todo),flush=True)
print("all soft pairs failing 5:2, exact optima:",sorted(hist.items()))
print("proof types:",dict(sources),"elapsed in optimization:",int(monotonic()-start))
for q,ex in sorted(examples.items(),key=lambda kv:F(kv[0])):
    print("example",q,ex)
```
