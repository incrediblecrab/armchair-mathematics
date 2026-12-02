```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
from random import Random
from time import monotonic
from pysat.solvers import Solver

# Turn 9's demand(bits(S),d) exhausted its input after the first forbidden
# color set. Every subsequent clause was empty before its activation guard.
# Freeze the neighborhood, and retest the reported instance independently
# before resuming the two-component experiment.
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def mask(vs): return sum(1 << v for v in vs)
def lit(v,c): return 4*v+c+1
def variables(n):
    for v in range(n):
        yield [lit(v,c) for c in range(4)]
        for c,d in combinations(range(4),2):
            yield [-lit(v,c),-lit(v,d)]
def demand(neighbors,d):
    S = tuple(neighbors)
    if d:
        for bad in combinations(range(4),d-1):
            yield [lit(w,c) for w in S for c in range(4) if c not in bad]

for k in range(1,7):
    clauses = list(demand(iter(range(k)),min(k,3)))
    for row in product(range(4),repeat=k):
        truth = {lit(v,c) for v,c in enumerate(row)}
        assert all(truth.intersection(cl) for cl in clauses) == (len(set(row))>=min(k,3))

def structure(F):
    n = max(map(max,F))+1
    N = [0]*n; I = [0]*n; E = defaultdict(list)
    for i,f in enumerate(F):
        for v in f: I[v] |= 1<<i
        for v,w in combinations(f,2):
            N[v] |= 1<<w; N[w] |= 1<<v
            E[tuple(sorted((v,w)))].append(i)
    assert n-len(E)+len(F)==1 and set(map(len,E.values()))=={1,2}
    G = {0:tuple(F[0])}; todo = deque([0])
    while todo:
        i = todo.popleft(); f = G[i]
        for j,v in enumerate(f):
            w = f[(j+1)%3]
            for t in E[tuple(sorted((v,w)))]:
                if t==i: continue
                if t not in G:
                    G[t]=(w,v,next(x for x in F[t] if x not in (v,w)))
                    todo.append(t)
                else:
                    g=G[t]; assert g[(g.index(w)+1)%3]==v
    assert len(G)==len(F)
    return n,N,I,E,G

def expanded(N,F,M):
    adj = [set(bits(s)) for s in N]
    for i in bits(M):
        x = len(adj); adj.append(set(F[i]))
        for v in F[i]: adj[v].add(x)
    return adj

def independent(adj):
    with Solver(name='m22',bootstrap_with=variables(len(adj))) as s:
        for S in adj:
            for cl in demand(S,min(3,len(S))): s.add_clause(cl)
        if not s.solve(): return None
        mod = set(s.get_model())
        col = [next(c for c in range(4) if lit(v,c) in mod) for v in range(len(adj))]
        assert all(len({col[w] for w in S})>=min(3,len(S)) for S in adj)
        return ''.join(map(str,col))

def canon(row):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in row)

Fbad=[(0,1,5),(0,5,4),(1,2,6),(1,6,5),(2,3,7),(2,7,6),
      (4,5,8),(5,9,8),(5,6,10),(5,10,9),(6,7,11),(6,11,10)]
A0=(8,9); B0=(1,2,3,7,11); M0=mask((1,8))
n,N,I,E,G=structure(Fbad)
adj=expanded(N,Fbad,M0)
assert [i for i,f in enumerate(Fbad) if not set(f)&set(A0+B0)]==list(bits(M0))
ports=sorted(set(range(n))-set(A0+B0))
seen=set(); bins=Counter()
for word in product(range(4),repeat=len(ports)):
    row=canon(word)
    if row in seen:continue
    seen.add(row); col=dict(zip(ports,row))
    if any(len({col[v] for v in Fbad[i]})<3 for i in bits(M0)):continue
    flag=0
    for bit,U in enumerate((A0,B0)):
        for w in product(range(4),repeat=len(U)):
            col.update(zip(U,w))
            if all(len({col[v] for v in bits(N[u])})>=min(3,N[u].bit_count()) for u in U):
                flag |= 1<<bit
                break
    bins[flag]+=1

# Count all expanded maps directly. Normalize the three neighbors of
# center 12: they are distinct in every solution by its actual demand.
root=tuple(Fbad[1]); col=[-1]*len(adj)
for c,v in enumerate(root): col[v]=c
rules=[(tuple(S),min(len(S),3)) for S in adj]
aff=[[r for r in rules if v in r[0]] for v in range(len(adj))]
order=[]; assigned=set(root)
while len(assigned)<len(adj):
    def priority(v):
        return sum(4**(3-min(3,len(set(S)-assigned-{v}))) for S,d in aff[v]),-v
    v=max(set(range(len(adj)))-assigned,key=priority)
    order.append(v); assigned.add(v)
def count(i):
    if i==len(order):return 1
    v=order[i]; total=0
    for c in range(4):
        col[v]=c
        for S,d in aff[v]:
            used=unassigned=0
            for w in S:
                if col[w]<0: unassigned+=1
                else: used |= 1<<col[w]
            if used.bit_count()+unassigned<d:break
        else:total+=count(i+1)
    col[v]=-1
    return total
norm=count(0)
assert bins[3] and norm
print('TURN9_CORRECTION',dict(ports=ports,bins=[bins[i] for i in range(4)],
      normalized_expanded_maps=norm,labeled_expanded_maps=24*norm,
      independent_original_witness=independent(adj)),flush=True)

rng=Random(80104)
def mesh(w,h):
    F=[]
    for y in range(h-1):
        for x in range(w-1):
            a=y*w+x; b,c,d=a+1,a+w+1,a+w
            F+= [(a,b,c),(a,c,d)] if rng.randrange(2) else [(a,b,d),(b,c,d)]
    return F
def ann(r,k):
    while True:
        t=[0]*r
        for _ in range(k):t[rng.randrange(r)]+=1
        if max(t)<k:break
    j=0; F=[]
    for i,x in enumerate(t):
        for _ in range(x):
            F.append((i,r+j,r+(j+1)%k)); j=(j+1)%k
        F.append((i,(i+1)%r,r+j))
    if rng.randrange(2):
        F.extend((r+i,r+(i+1)%k,r+k) for i in range(k))
    else:
        p=list(range(r,r+k))
        while len(p)>3:
            j=rng.randrange(len(p)); F.append((p[j-1],p[j],p[(j+1)%len(p)])); p.pop(j)
        F.append(tuple(p))
    return F
disks=[]
for j in range(8):
    for w,h in ((4,3),(4,4),(5,3)):disks.append(('mesh',mesh(w,h)))
    for r,k in ((7,4),(8,5),(9,5),(8,7)):disks.append(('ann',ann(r,k)))

def pairs(n,N,I,E,m):
    full=(1<<n)-1; rim=[mask(e) for e,t in E.items() if len(t)==1]
    parts={}; level={1<<v for v in range(n)}
    for size in range(1,8):
        nxt=set()
        for u in level:
            bd=bl=0
            for v in bits(u):bd|=N[v]; bl|=I[v]
            bd&=~u
            parts[u]=(bd,bl,any(u&e==e for e in rim))
            if size<7:nxt.update(u|(1<<v) for v in bits(bd))
        level=nxt
    items=[]
    for a,(p,fa,r) in parts.items():
        if not r:continue
        allowed=full^(a|p); b=allowed
        while b:
            if b in parts:
                q,fb,t=parts[b]; sh=(p&q).bit_count()
                if sh>=2 and not(t and b<a):
                    M=((1<<m)-1)&~(fa|fb)
                    if all(M&I[v] for v in bits(full^(a|b))):items.append((a,b,M,sh))
            b=(b-1)&allowed
    return parts,items

# Embed a tree inside the bare triangles of this component. Its leaves
# are external neighbors; their contour order permits noncrossing caps.
def contour(bd,bl,I,E,G,variant):
    inc=list(bits(bl)); root=inc[variant%len(inc)]
    adj=defaultdict(set); visited={root}; todo=deque([root])
    while todo:
        i=todo.popleft(); f=G[i]
        nb=[t for j,v in enumerate(f) for t in E[tuple(sorted((v,f[(j+1)%3])))]
            if t!=i and bl>>t&1]
        for t in (nb[::-1] if variant&1 else nb):
            if t not in visited:
                visited.add(t); todo.append(t); adj[i].add(t); adj[t].add(i)
    assert len(visited)==len(inc)
    for v in bits(bd):
        z=list(bits(I[v]&bl)); adj[z[(v+variant)%len(z)]].add(~v)
    def walk(i,parent):
        f=G[i]; order=[]
        for j,v in enumerate(f):
            if ~v in adj[i]:order.append(~v)
            order.extend(t for t in E[tuple(sorted((v,f[(j+1)%3])))] if t in adj[i])
        if parent is not None:
            j=order.index(parent); order=order[j+1:]+order[:j]
        for t in order:
            if t<0:yield ~t
            else:yield from walk(t,i)
    p=tuple(walk(root,None))
    assert len(p)==bd.bit_count() and mask(p)==bd
    return min(q[i:]+q[:i] for q in (p,p[::-1]) for i in range(len(p)))

@lru_cache(None)
def rgs(k):
    if not k:return ((),)
    return tuple(p+(c,) for p in rgs(k-1) for c in range(min(3,max(p,default=-1)+1)+1))
@lru_cache(None)
def dis(p):
    if len(p)==2:return ((),)
    out=[]
    for j in range(1,len(p)-1):
        for mid in combinations(range(1,len(p)-1),j):
            ix=(0,)+mid+(len(p)-1,)
            for sub in product(*(dis(p[v:w+1]) for v,w in zip(ix,ix[1:]))):
                out.append((tuple(p[v] for v in ix),)+sum(sub,()))
    return tuple(out)
@lru_cache(None)
def caps(k):
    if k<=2:return (tuple(range(k)),),((1,()),)
    W=tuple(w for w in rgs(k) if all(w[i]!=w[i-1] for i in range(k)))
    allwords=(1<<len(W))-1; cells={}; out={}
    for reg in dis(tuple(range(k))):
        code=allwords
        for q in reg:
            if q not in cells:
                cells[q]=mask(i for i,w in enumerate(W) if len({w[v] for v in q})<=3
                              and all(w[v]!=w[q[j-1]] for j,v in enumerate(q)))
            code &= cells[q]
        assert code
        out.setdefault(code,reg)
    return W,tuple(sorted(out.items(),key=lambda z:(z[0].bit_count(),len(z[1]),z[1])))

@lru_cache(maxsize=60000)
def local(k,spec):
    W,lib=caps(k)
    with Solver(name='g3',bootstrap_with=variables(k+len(spec))) as s:
        for ns,d in spec:
            for cl in demand(ns,d):s.add_clause(cl)
        yes=no=0
        for code,reg in lib:
            if code&no:continue
            for i in bits(code&~yes):
                if s.solve(assumptions=[lit(v,c) for v,c in enumerate(W[i])]):yes|=1<<i
                else:no|=1<<i;break
            else:return reg,code.bit_count()

def certificate(u,part,N,I,E,G):
    bd,bl,_=part; vs=tuple(bits(u)); ds=[min(3,N[v].bit_count()) for v in vs]
    order=contour(bd,bl,I,E,G,0)
    for k in range(min(8,len(order))+1):
        for t in combinations(sorted(order),k):
            q=mask(t)
            if any((N[v]&(q|u)).bit_count()<d for v,d in zip(vs,ds)):continue
            tried=set()
            for variant in range(1 if k<=3 else 4):
                pp=order if not variant else contour(bd,bl,I,E,G,variant)
                p=tuple(w for w in pp if q>>w&1)
                if p in tried:continue
                tried.add(p); index={w:i for i,w in enumerate(p+vs)}
                spec=tuple((tuple(sorted(index[w] for w in bits(N[v]&(q|u)))),d)
                           for v,d in zip(vs,ds))
                cert=local(k,spec)
                if cert is not None:return (p,*cert)

# Materialize both virtual caps. This check is independent of the contour
# argument: test the actual simple constraint graph for planarity, find
# a proper coloring, then extend that specific touched coloring.
def cap_graph(n,F,M,ca,cb):
    new=n; es={tuple(sorted(e)) for i in bits(M) for e in combinations(F[i],2)}
    for p,reg,_ in (ca,cb):
        if len(p)==2:es.add(tuple(sorted(p)))
        for q in reg:
            vs=[p[i] for i in q]
            es.update(tuple(sorted((v,vs[j-1]))) for j,v in enumerate(vs))
            if len(q)>3:
                es.update((v,new) for v in vs);new+=1
    return new,es
def verify_witness(F,N,M,col):
    adj=expanded(N,F,M)
    for i in bits(M):
        missing=set(range(4))-{col[v] for v in F[i]}
        assert len(missing)==1
        col.append(missing.pop())
    assert all(len({col[w] for w in S})>=min(3,len(S)) for S in adj)
    return ''.join(map(str,col))

import networkx as nx
start=monotonic(); stats=defaultdict(Counter); hist=Counter(); rec={}
for di,(tag,F) in enumerate(disks):
    if monotonic()-start>200:break
    n,N,I,E,G=structure(F); parts,items=pairs(n,N,I,E,len(F))
    st=stats[tag]; st['disks']+=1; cc={}
    with Solver(name='g3',bootstrap_with=variables(n)) as s:
        fo=4*n+1; vo=fo+len(F)
        for i,f in enumerate(F):
            for v,w in combinations(f,2):
                for c in range(4):s.add_clause([-(fo+i),-lit(v,c),-lit(w,c)])
        for v,S in enumerate(N):
            for cl in demand(bits(S),min(3,S.bit_count())):s.add_clause([-(vo+v)]+cl)
        for a,b,M,sh in items:
            for u in (a,b):
                if u not in cc:
                    cc[u]=certificate(u,parts[u],N,I,E,G)
                    hist[len(cc[u][0]) if cc[u] is not None else -1]+=1
            ca,cb=cc[a],cc[b]
            pin=[fo+i for i in bits(M)]+[vo+v for v in bits(a|b)]
            if not s.solve(assumptions=pin):
                print("EMPTY",dict(F=F,A=list(bits(a)),B=list(bits(b)),M=list(bits(M)),
                                   independent_original_witness=independent(expanded(N,F,M))),flush=True)
                raise SystemExit
            mod=set(s.get_model())
            word=verify_witness(F,N,M,[next(c for c in range(4) if lit(v,c) in mod) for v in range(n)])
            st['nonempty']+=1; st['shared_'+str(sh)]+=1
            if ca is None or cb is None:
                st['without_double_cap']+=1
                rec.setdefault('without_double_cap',(di,F,list(bits(a)),list(bits(b)),list(bits(M)),ca,cb,word))
                continue
            st['double_cap']+=1
            new,es=cap_graph(n,F,M,ca,cb)
            assert nx.check_planarity(nx.Graph(list(es)))[0]
            st['planarity_checked']+=1
            key=(max(len(ca[0]),len(cb[0])),sh,parts[a][0].bit_count()+parts[b][0].bit_count())
            if key>rec.get('key',(-1,)):
                with Solver(name='m22',bootstrap_with=variables(new)) as sl:
                    for v,w in es:
                        for c in range(4):sl.add_clause([-lit(v,c),-lit(w,c)])
                    assert sl.solve()
                    md=set(sl.get_model())
                    for v in bits(((1<<n)-1)^(a|b)):
                        sl.add_clause([next(lit(v,c) for c in range(4) if lit(v,c) in md)])
                    for v in bits(a|b):
                        for cl in demand(bits(N[v]),min(3,N[v].bit_count())):sl.add_clause(cl)
                    assert sl.solve()
                    md=set(sl.get_model())
                    cw=verify_witness(F,N,M,[next(c for c in range(4) if lit(v,c) in md) for v in range(n)])
                rec['key']=key
                rec['largest']=(di,F,list(bits(a)),list(bits(b)),list(bits(M)),ca,cb,cw)
print('COMPLETE_DISKS_AND_PAIRS',{g:dict(z) for g,z in stats.items()})
print('CERTIFIED_WIDTH_BY_DISK_COMPONENT',dict(sorted(hist.items())))
print('RECORDS',rec)
```
