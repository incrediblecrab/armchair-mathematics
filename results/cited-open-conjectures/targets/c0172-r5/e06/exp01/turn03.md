```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter, deque
from time import monotonic
import math
import numpy as np
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
C = range(4)
def canon(c):
    ren = {}
    return tuple(ren.setdefault(x,len(ren)) for x in c)
patterns = [c for c in product(C,repeat=4) if canon(c)==c]
idx = {c:i for i,c in enumerate(patterns)}
cap = [15 if x.bit_count()>=3 else x for x in range(16)]
def mask(xs):
    m=0
    for x in xs: m |= 1<<x
    return m
def pack(ms):
    return sum(cap[m]<<(4*i) for i,m in enumerate(ms))
def unpack(r):
    return tuple((r>>(4*i))&15 for i in C)
def maxima(rs):
    ans=[]
    for r in sorted(set(rs),key=lambda r:(-r.bit_count(),r)):
        if not any((r&t)==r for t in ans): ans.append(r)
    return tuple(sorted(ans))
def contained(s,t):
    return all(all(any((x&y)==x for y in b) for x in a) for a,b in zip(s,t))

def tile(o,w):
    p,q=(o+1)%4,(o+3)%4
    path=[o,*range(4,3+len(w)),(o+2)%4]
    n=3+len(w)
    fs=[]
    for a,b,d in zip(path,path[1:],map(int,w)):
        for pole,bit in ((p,1),(q,2)):
            if d&bit:
                fs.extend([(a,b,n),(a,pole,n),(b,pole,n)])
                n+=1
            else:
                fs.append((a,b,pole))
    adj=[set() for _ in range(n)]
    for f in fs:
        for i,j in combinations(f,2):
            adj[i].add(j); adj[j].add(i)
    return adj,fs

def direct(o,w):
    adj,_=tile(o,w)
    result=[]
    for c in patterns:
        rows=set()
        for rest in product(C,repeat=len(adj)-4):
            x=c+rest
            if all(len({x[j] for j in adj[i]})>=min(3,len(adj[i]))
                   for i in range(4,len(adj))):
                rows.add(pack(mask(x[j] for j in adj[i]) for i in C))
        result.append(maxima(rows))
    return tuple(result)

perms={p:tuple(mask(p[i] for i in C if (m>>i)&1) for m in range(16))
       for p in permutations(C)}
keys={}
for c in product(C,repeat=4):
    names=tuple(dict.fromkeys(c))
    keys[c]=idx[canon(c)],perms[names+tuple(i for i in C if i not in names)]
@lru_cache(None)
def named(s,c):
    i,p=keys[c]
    return tuple(tuple(p[m] for m in unpack(r)) for r in s[i])
def append(s,t):
    result=[]
    for a,p,b,q in patterns:
        rows=set()
        for x in C:
            for am,pm,xm,qm in named(s,(a,p,x,q)):
                for xn,pn,bn,qn in named(t,(x,p,b,q)):
                    if cap[xm|xn]==15:
                        rows.add(pack((am,pm|pn,bn,qm|qn)))
        result.append(maxima(rows))
    return tuple(result)
def rotate(s):
    return tuple(maxima(pack(r[-1:]+r[:-1]) for r in named(s,c[1:]+c[:1]))
                 for c in patterns)

single=[direct(0,str(i)) for i in C]
longs={}
q=deque()
for i,j in product(C,repeat=2):
    s=append(single[i],single[j])
    w=f"{i}{j}"
    assert s==direct(0,w) and rotate(s)==direct(1,w)
    if s not in longs: longs[s]=w; q.append(s)
while q:
    s=q.popleft()
    for i,t in enumerate(single):
        u=append(s,t)
        if u not in longs: longs[u]=longs[s]+str(i); q.append(u)
print("arbitrary lengths >=2: states, transitions, shortest representatives by length",
      len(longs),4*len(longs),sorted(Counter(map(len,longs.values())).items()),flush=True)
catalog=[]
for s,w in [(s,str(i)) for i,s in enumerate(single)]+list(longs.items()):
    for o,t in enumerate((s,rotate(s))):
        adj,_=tile(o,w)
        catalog.append(((o,w),t,tuple(min(3,len(a)) for a in adj[:4])))
hard={}
for e in (-1,0,1,2,3):
    cl={}
    for k,s,d in catalog:
        if e>=0:
            s=tuple(maxima(r|(15<<(4*e)) for r in a
                           if unpack(r)[e].bit_count()>=d[e]) for a in s)
        if s not in cl or (len(k[1]),k)<(len(cl[s][1]),cl[s]): cl[s]=k
    hard[e]=[(s,k) for s,k in cl.items()
             if not any(t!=s and contained(t,s) for t in cl)]
    assert all(any(contained(s,t) for s,k in hard[e]) for t in cl)
    print("extreme, types, minima:",e,len(cl),len(hard[e]),[k for s,k in hard[e]],flush=True)

def grid(w):
    return [(v,v+1,v+w+2,v+w+1) for j in range(2) for i in range(w)
            for v in [j*(w+1)+i]]
cube=[(4,5,6,7)]+[(i,(i+1)%4,(i+1)%4+4,i+4) for i in C]

def assemble(faces,words):
    n=max(map(max,faces))+1
    triangles=[]
    for f,(o,w) in zip(faces,words):
        a,fs=tile(o,w)
        verts=(*f,*range(n,n+len(a)-4))
        n+=len(a)-4
        triangles.extend(tuple(verts[i] for i in t) for t in fs)
    adj=[set() for _ in range(n)]
    for t in triangles:
        for u,v in combinations(t,2):
            assert u!=v
            adj[u].add(v); adj[v].add(u)
    return adj,triangles

def sat(adj):
    def lit(i,k): return 4*i+k+1
    clauses=[]
    for i,nb in enumerate(adj):
        clauses.append([lit(i,k) for k in C])
        clauses.extend([-lit(i,k),-lit(i,j)] for k,j in combinations(C,2))
        d=min(len(nb),3)
        if d:
            for palette in combinations(C,d-1):
                clauses.append([lit(j,k) for j in sorted(nb) for k in C if k not in palette])
    with Solver(name='g4',bootstrap_with=clauses) as solver:
        if not solver.solve(): return None
        pos=set(solver.get_model())
        x=tuple(next(k for k in C if lit(i,k) in pos) for i in range(len(adj)))
    assert all(len({x[j] for j in nb})>=min(3,len(nb)) for nb in adj)
    return x

def run(label,faces,budget):
    n=max(map(max,faces))+1
    edgeinc=Counter(tuple(sorted((f[i],f[(i+1)%4]))) for f in faces for i in C)
    sk=[set() for _ in range(n)]
    for u,v in edgeinc: sk[u].add(v); sk[v].add(u)
    exc=[next((i for i in C if len(sk[f[i]])==2),-1) for f in faces]
    assert all(sum(len(sk[v])==2 for v in f)<=1 for f in faces)
    types=[hard[e] for e in exc]
    shape=tuple(map(len,types))
    G=nx.Graph()
    rim={v for edge,m in edgeinc.items() if m==1 for v in edge}
    for v in range(n): G.add_node(v,rim=v in rim)
    G.add_edges_from(edgeinc)
    F={frozenset(f) for f in faces}
    group=[tuple(p[i] for i in range(n)) for p in
           nx.algorithms.isomorphism.GraphMatcher(G,G,node_match=lambda a,b:a==b).isomorphisms_iter()
           if {frozenset(p[v] for v in f) for f in faces}==F]
    remaining=np.ones(shape,dtype=np.bool_)
    flat=remaining.reshape(-1)
    done=set()
    calls=rects=0
    ptr=0
    tick=monotonic()
    def cover(c):
        nonlocal rects
        if c in done: return
        done.add(c)
        # One obligation for each two-color palette containing the colors
        # of all skeleton neighbors. Some incident face must leave it.
        obs=[]
        for v in range(n):
            if len(sk[v])<3: continue
            b=mask(c[j] for j in sk[v])
            for i,j in combinations(C,2):
                p=(1<<i)|(1<<j)
                if (b&p)==b: obs.append((v,p))
        opts=[]
        for f,ts in zip(faces,types):
            local=tuple(c[v] for v in f)
            duties=[(h,f.index(v),15^p) for h,(v,p) in enumerate(obs) if v in f]
            tables=[]
            for s,k in ts:
                tscores={sum(1<<h for h,i,outside in duties if row[i]&outside)
                         for row in named(s,local)}
                tables.append(tuple(tscores))
            opts.append(tables)
        @lru_cache(None)
        def eligible(i,req):
            return tuple(k for k,rs in enumerate(opts[i]) if any(r&req==req for r in rs))
        if not all(eligible(i,0) for i in range(len(faces))): return
        slots=[]
        for h,(v,p) in enumerate(obs):
            bit=1<<h
            poss=tuple(i for i,f in enumerate(faces) if v in f and eligible(i,bit))
            if not poss: return
            # If every nonempty row of a face supplies the bit, the bit is automatic.
            if any(all(r&bit for rs in opts[i] for r in rs) for i in poss): continue
            slots.append((bit,poss))
        slots.sort(key=lambda t:len(t[1]))
        req=[0]*len(faces)
        def visit(j):
            nonlocal rects
            if j==len(slots):
                ix=[eligible(i,a) for i,a in enumerate(req)]
                remaining[np.ix_(*ix)]=False
                rects+=1
                return
            bit,poss=slots[j]
            for i in poss:
                a=req[i]
                if eligible(i,a|bit):
                    req[i]=a|bit
                    visit(j+1)
                    req[i]=a
        visit(0)

    print("starting",label,"minimal ordered choices",flat.size,"symmetries",len(group),flush=True)
    while ptr<flat.size:
        ptr+=int(flat[ptr:].argmax())
        if not flat[ptr]: break
        if monotonic()-tick>budget:
            print("PARTIAL",label,"remaining",np.count_nonzero(flat),"seeds",calls,
                  "corner patterns",len(done),"rectangles",rects,flush=True)
            return
        ix=tuple(map(int,np.unravel_index(ptr,shape)))
        words=[ts[k][1] for ts,k in zip(types,ix)]
        adj,tris=assemble(faces,words)
        x=sat(adj)
        calls+=1
        if x is None:
            print("EMPTY candidate",label,"faces",faces,"tile words",words,"triangles",tris,flush=True)
            return
        for perm in group:
            cover(canon(tuple(x[v] for v in perm)))
        assert not flat[ptr],(label,words,x)
        ptr+=1
    print("COMPLETE",label,"ordered minima",flat.size,"uncovered",np.count_nonzero(flat),
          "SAT seeds",calls,"skeleton color patterns",len(done),"rectangles",rects,
          "seconds",round(monotonic()-tick,2),flush=True)

run("2x2",grid(2),45)
run("cube",cube,80)
run("2x3",grid(3),max(2,270-(monotonic()-start)))
```
