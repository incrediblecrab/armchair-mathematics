```python
from itertools import combinations, product
from collections import Counter, defaultdict, deque
from functools import lru_cache
from random import Random
from time import monotonic
from pysat.solvers import Solver

# A component's face-star need not be a disk. Inside its triangles, take
# a dual spanning tree and attach each external neighbor as a leaf, by a
# segment inside one incident triangle. A thin neighborhood gives a disk
# with the leaves in contour order. Any subsequence of these ports supports
# a virtual polygon cap. Trees for the two components use disjoint face
# interiors, even if some of their leaves are the same vertices.
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(vs): return sum(1<<v for v in vs)
def edge(a,b): return (a,b) if a<b else (b,a)
def lit(v,c): return 4*v+c+1
def variables(n):
    for v in range(n):
        yield [lit(v,c) for c in range(4)]
        for c,d in combinations(range(4),2): yield [-lit(v,c),-lit(v,d)]
def demand(S,d):
    for bad in combinations(range(4),d-1):
        yield [lit(w,c) for w in S for c in range(4) if c not in bad]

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
    j=0;F=[]
    for i,x in enumerate(t):
        for _ in range(x):
            F.append((i,r+j,r+(j+1)%k));j=(j+1)%k
        F.append((i,(i+1)%r,r+j))
    if rng.randrange(2):
        F.extend((r+i,r+(i+1)%k,r+k) for i in range(k))
    else:
        p=list(range(r,r+k))
        while len(p)>3:
            j=rng.randrange(len(p));F.append((p[j-1],p[j],p[(j+1)%len(p)]));p.pop(j)
        F.append(tuple(p))
    return F
disks=[]
for j in range(8):
    for w,h in ((4,3),(4,4),(5,3)):disks.append(('mesh',mesh(w,h)))
    for r,k in ((7,4),(8,5),(9,5),(8,7)):disks.append(('ann',ann(r,k)))

def topology(F):
    n=max(map(max,F))+1
    N=[0]*n; I=[0]*n; D=defaultdict(list)
    for i,f in enumerate(F):
        for v in f:I[v]|=1<<i
        for v,w in combinations(f,2):
            N[v]|=1<<w;N[w]|=1<<v;D[edge(v,w)].append(i)
    assert n-len(D)+len(F)==1 and {len(x) for x in D.values()}=={1,2}
    oriented={0:tuple(F[0])};queue=deque([0])
    while queue:
        i=queue.popleft();f=oriented[i]
        for j,v in enumerate(f):
            w=f[(j+1)%3]
            for t in D[edge(v,w)]:
                if t==i:continue
                z=next(x for x in F[t] if x not in (v,w))
                if t not in oriented:
                    oriented[t]=(w,v,z);queue.append(t)
                else:
                    g=oriented[t];assert g[(g.index(w)+1)%3]==v
    assert len(oriented)==len(F)
    return n,N,I,D,oriented,[mask(f) for f in F]

def parts_pairs(n,N,I,D,fm):
    full=(1<<n)-1
    re=[mask(e) for e,inc in D.items() if len(inc)==1]
    parts={}
    level={1<<v for v in range(n)}
    for size in range(1,8):
        nxt=set()
        for s in level:
            bd=bl=0
            for v in bits(s):bd|=N[v];bl|=I[v]
            bd&=~s
            parts[s]=(bd,bl,any(s&e==e for e in re))
            if size<7:nxt.update(s|(1<<v) for v in bits(bd))
        level=nxt
    out=[]
    for a,(p,bl,r) in parts.items():
        if not r:continue
        allowed=full^(a|p);b=allowed
        while b:
            if b in parts:
                q,br,t=parts[b];sh=(p&q).bit_count()
                if sh>=2 and not(t and b<a):
                    M=((1<<len(fm))-1)&~(bl|br)
                    if all(M&I[v] for v in bits(full^(a|b))):
                        out.append((a,b,M,sh))
            b=(b-1)&allowed
    return parts,out

def tree_order(s,part,I,D,G,variant):
    bd,bl,_=part;inc=list(bits(bl)); root=inc[variant%len(inc)]
    adj=defaultdict(set);used={root};queue=deque([root])
    while queue:
        i=queue.popleft();f=G[i]
        nb=[t for j,v in enumerate(f) for t in D[edge(v,f[(j+1)%3])]
            if t!=i and (bl>>t)&1]
        for t in (nb[::-1] if variant&1 else nb):
            if t not in used:
                used.add(t);queue.append(t);adj[i].add(t);adj[t].add(i)
    assert len(used)==len(inc)
    for v in bits(bd):
        choices=list(bits(I[v]&bl))
        adj[choices[(v+variant)%len(choices)]].add(~v)
    def walk(i,parent):
        f=G[i];order=[]
        for j,v in enumerate(f):
            if ~v in adj[i]:order.append(~v)
            order.extend(t for t in D[edge(v,f[(j+1)%3])] if t in adj[i])
        if parent is not None:
            j=order.index(parent);order=order[j+1:]+order[:j]
        for t in order:
            if t<0:yield ~t
            else:yield from walk(t,i)
    P=tuple(walk(root,None))
    assert len(P)==bd.bit_count() and mask(P)==bd
    return min(q[i:]+q[:i] for q in (P,P[::-1]) for i in range(len(P)))

def star_type(F,s,part):
    bd,bl,_=part;fs=[F[i] for i in bits(bl)]
    E=Counter(edge(v,w) for f in fs for v,w in combinations(f,2))
    boundary=Counter(v for e,z in E.items() if z==1 for v in e)
    if len(set(v for f in fs for v in f))-len(E)+len(fs)!=1 or any(z!=2 for z in boundary.values()):
        return 'irregular_star'
    if any(v not in boundary for v in bits(bd)):return 'nonperipheral'
    return 'wide' if bd.bit_count()>8 else 'ordinary'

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
            a=(0,)+mid+(len(p)-1,)
            for sub in product(*(dis(p[v:w+1]) for v,w in zip(a,a[1:]))):
                out.append((tuple(p[v] for v in a),)+sum(sub,()))
    return tuple(out)
@lru_cache(None)
def caps(k):
    if k<=2:return (tuple(range(k)),),((1,()),)
    W=tuple(w for w in rgs(k) if all(w[i]!=w[i-1] for i in range(k)))
    allwords=(1<<len(W))-1
    face={};out={}
    for reg in dis(tuple(range(k))):
        code=allwords
        for q in reg:
            if q not in face:
                face[q]=mask(i for i,w in enumerate(W) if len({w[v] for v in q})<=3
                             and all(w[v]!=w[q[j-1]] for j,v in enumerate(q)))
            code &= face[q]
        assert code
        out.setdefault(code,reg)
    return W,tuple(sorted(out.items(),key=lambda z:(z[0].bit_count(),len(z[1]),z[1])))

@lru_cache(maxsize=60000)
def local(k,spec):
    # All unselected external neighbors are ignored, but the RHS is
    # min(3, ACTUAL degree), not a demand truncated to the selected graph.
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
            else:return (reg,code.bit_count())
    return None

def certificate(F,N,I,D,G,s,part):
    bd=part[0];inner=tuple(bits(s));ty=star_type(F,s,part)
    ns=[N[v] for v in inner]
    ds=[min(3,S.bit_count()) for S in ns]
    required=[(S&bd,max(0,d-(S&s).bit_count())) for S,d in zip(ns,ds)]
    P0=tree_order(s,part,I,D,G,0)
    for k in range(min(8,len(P0))+1):
        eligible=[]
        for t in combinations(sorted(P0),k):
            q=mask(t)
            if all((e&q).bit_count()>=h for e,h in required):
                eligible.append(q)
        if not eligible:continue
        orders=[P0]
        if k>=4 and ty in ('irregular_star','nonperipheral'):
            orders.extend(tree_order(s,part,I,D,G,z) for z in (1,2,3))
        tried=set()
        for q in eligible:
            for P in orders:
                p=tuple(v for v in P if q>>v&1)
                if p in tried:continue
                tried.add(p);ids={v:i for i,v in enumerate(p+inner)}
                spec=tuple((tuple(sorted(ids[w] for w in bits(S&(s|q)))),d) for S,d in zip(ns,ds))
                ret=local(k,spec)
                if ret:return ty,(p,*ret)
    return ty,None

def original(F,N,M,col=None):
    adj=[set(bits(S)) for S in N]
    for i in bits(M):
        x=len(adj);adj.append(set(F[i]))
        for v in F[i]:adj[v].add(x)
        if col is not None:
            missing=set(range(4))-{col[v] for v in F[i]}
            assert len(missing)==1;col.append(missing.pop())
    if col is not None:
        assert all(len({col[w] for w in S})>=min(3,len(S)) for S in adj)
        return ''.join(map(str,col))
    with Solver(name='m22',bootstrap_with=variables(len(adj))) as s:
        for S in adj:
            for cl in demand(S,min(3,len(S))):s.add_clause(cl)
        return s.solve()

# Independently materialize both certificate caps for a stress-case. Use a
# proper coloring of their union with centered edges, then reconstruct the
# unrestricted coloring, with no constraints between the component colors.
def materialize(n,F,M,N,a,b,ca,cb):
    import networkx as nx
    E={edge(v,w) for i in bits(M) for v,w in combinations(F[i],2)}
    new=n
    for p,reg,_ in (ca,cb):
        if len(p)==2:E.add(edge(*p))
        for q in reg:
            vs=[p[i] for i in q]
            E.update(edge(v,vs[j-1]) for j,v in enumerate(vs))
            if len(q)>3:
                E.update(edge(new,v) for v in vs);new+=1
    assert nx.check_planarity(nx.Graph(list(E)))[0]
    with Solver(name='m22',bootstrap_with=variables(new)) as sl:
        for v,w in E:
            for c in range(4):sl.add_clause([-lit(v,c),-lit(w,c)])
        assert sl.solve()
        md=set(sl.get_model())
        ports={v for e in E for v in e if v<n}
        for v in ports:sl.add_clause([next(lit(v,c) for c in range(4) if lit(v,c) in md)])
        for v in bits(a|b):
            for cl in demand(bits(N[v]),min(3,N[v].bit_count())):sl.add_clause(cl)
        assert sl.solve()
        md=set(sl.get_model());col=[next(c for c in range(4) if lit(v,c) in md) for v in range(n)]
    return original(F,N,M,col)

start=monotonic();counts=defaultdict(Counter);width=Counter();types=Counter();rec={}
for di,(tag,F) in enumerate(disks):
    if monotonic()-start>200:break
    n,N,I,D,G,fm=topology(F)
    parts,items=parts_pairs(n,N,I,D,fm)
    cc={};st=counts[tag];st['disks']+=1
    with Solver(name='g3',bootstrap_with=variables(n)) as s:
        fo=4*n+1;vo=fo+len(F)
        for i,f in enumerate(F):
            for v,w in combinations(f,2):
                for c in range(4):s.add_clause([-(fo+i),-lit(v,c),-lit(w,c)])
        for v,S in enumerate(N):
            for cl in demand(bits(S),min(3,S.bit_count())):s.add_clause([-(vo+v)]+cl)
        for a,b,M,sh in items:
            for u in (a,b):
                if u not in cc:
                    ty,cap=certificate(F,N,I,D,G,u,parts[u]);cc[u]=(ty,cap)
                    types[ty,cap is not None]+=1
                    if cap:width[len(cap[0])]+=1
            (ta,ca),(tb,cb)=cc[a],cc[b]
            st['pairs']+=1;st['double']+=bool(ca and cb)
            st['nonordinary_pair']+=ta!='ordinary' or tb!='ordinary'
            pin=[fo+i for i in bits(M)]+[vo+v for v in bits(a|b)]
            if not s.solve(assumptions=pin):
                print("EMPTY",dict(F=F,A=list(bits(a)),B=list(bits(b)),M=list(bits(M)),
                                   independent_original_SAT=original(F,N,M)),flush=True)
                raise SystemExit
            md=set(s.get_model())
            word=original(F,N,M,[next(c for c in range(4) if lit(v,c) in md) for v in range(n)])
            if not(ca and cb):
                key='uncertified'
            elif ta!='ordinary' or tb!='ordinary':
                key='exceptional_star'
            else:continue
            score=(sh,parts[a][0].bit_count()+parts[b][0].bit_count())
            if key not in rec or score>rec[key][0]:
                cw=materialize(n,F,M,N,a,b,ca,cb) if ca and cb else None
                rec[key]=(score,dict(F=F,M=list(bits(M)),A=list(bits(a)),B=list(bits(b)),
                    types=(ta,tb),external_sizes=(parts[a][0].bit_count(),parts[b][0].bit_count()),
                    caps=(ca,cb),original_witness=word,cap_derived_witness=cw))
print('PAIR_COUNTS',{t:dict(c) for t,c in counts.items()})
print('COMPONENT_INSTANCES',dict(types),'CERTIFICATE_PORT_WIDTH',dict(sorted(width.items())),
      'CACHE',local.cache_info())
for k,v in rec.items():print(k,*v)
```
