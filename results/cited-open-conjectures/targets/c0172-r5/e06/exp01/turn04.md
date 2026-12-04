```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
import networkx as nx
from pysat.solvers import Solver

C=range(4)
def canon(c):
    ren={}
    return tuple(ren.setdefault(x,len(ren)) for x in c)
patterns=[c for c in product(C,repeat=4) if canon(c)==c]
def mask(xs):
    m=0
    for x in xs: m|=1<<x
    return m
def maximal(rs):
    ans=[]
    for r in sorted(set(rs),key=lambda a:(-a.bit_count(),a)):
        if not any((r&t)==r for t in ans): ans.append(r)
    return tuple(sorted(ans))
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
            else: fs.append((a,b,pole))
    adj=[set() for _ in range(n)]
    for f in fs:
        for i,j in combinations(f,2):
            adj[i].add(j); adj[j].add(i)
    return adj,fs

# Representatives proved sufficient by the arbitrary-length closure in turn 3.
hard={
 -1:"00 10 01 11 02 12 03 13 000 001 002 020 010 033",
 0:"00 10 01 02 12 03 13 020 010 033",
 1:"00 10 01 11 12 03 13 001 010 033",
 2:"00 10 01 11 02 03 13 001 002 033",
 3:"00 10 11 02 12 03 13 002 020 033"}
hard={e:[(int(s[0]),s[1:]) for s in a.split()] for e,a in hard.items()}
@lru_cache(None)
def direct(k):
    adj,_=tile(*k)
    out={}
    for c in patterns:
        rows=set()
        for rest in product(C,repeat=len(adj)-4):
            x=c+rest
            if all(len({x[j] for j in adj[i]})>=min(3,len(adj[i]))
                   for i in range(4,len(adj))):
                rows.add(tuple(mask(x[j] for j in a) for a in adj[:4]))
        out[c]=rows
    return out,tuple(min(3,len(a)) for a in adj[:4])
ren={p:tuple(mask(p[i] for i in C if (m>>i)&1) for m in range(16))
     for p in permutations(C)}
@lru_cache(None)
def rows(k,e,c):
    out,d=direct(k)
    a=tuple(dict.fromkeys(c))
    p=ren[a+tuple(i for i in C if i not in a)]
    packed=maximal(sum((15 if i==e or m.bit_count()>=3 else p[m])<<(4*i)
                       for i,m in enumerate(row)) for row in out[canon(c)]
                   if e<0 or row[e].bit_count()>=d[e])
    return tuple(tuple((r>>(4*i))&15 for i in C) for r in packed)

def grid(w):
    return [(v,v+1,v+w+2,v+w+1) for j in range(2) for i in range(w)
            for v in [j*(w+1)+i]]
cube=[(4,5,6,7)]+[(i,(i+1)%4,(i+1)%4+4,i+4) for i in C]

def assemble(faces,words):
    n=max(map(max,faces))+1
    tris=[]
    for f,k in zip(faces,words):
        a,fs=tile(*k)
        vs=(*f,*range(n,n+len(a)-4))
        n+=len(a)-4
        tris.extend(tuple(vs[i] for i in t) for t in fs)
    adj=[set() for _ in range(n)]
    for t in tris:
        for u,v in combinations(t,2):
            assert u!=v
            adj[u].add(v); adj[v].add(u)
    return adj,tris
def sat(adj):
    lit=lambda i,k:4*i+k+1
    clauses=[]
    for i,nb in enumerate(adj):
        clauses.append([lit(i,k) for k in C])
        clauses.extend([-lit(i,k),-lit(i,j)] for k,j in combinations(C,2))
        d=min(len(nb),3)
        if d:
            for palette in combinations(C,d-1):
                clauses.append([lit(j,k) for j in sorted(nb) for k in C if k not in palette])
    with Solver(name='g4',bootstrap_with=clauses) as so:
        if not so.solve(): return None
        pos=set(so.get_model())
        x=tuple(next(k for k in C if lit(i,k) in pos) for i in range(len(adj)))
    assert all(len({x[j] for j in nb})>=min(3,len(nb)) for nb in adj)
    return x

def run(label,faces,budget):
    start=monotonic()
    n=max(map(max,faces))+1
    K=len(faces)
    inc=Counter(tuple(sorted((f[i],f[(i+1)%4]))) for f in faces for i in C)
    sk=[set() for _ in range(n)]
    for u,v in inc: sk[u].add(v); sk[v].add(u)
    exc=[next((i for i in C if len(sk[f[i]])==2),-1) for f in faces]
    assert all(sum(len(sk[v])==2 for v in f)<=1 for f in faces)
    assert all(sum(v in f for f in faces)==1 for v in range(n) if len(sk[v])==2)
    types=[hard[e] for e in exc]
    shape=tuple(map(len,types))
    G=nx.Graph()
    rim={v for edge,m in inc.items() if m==1 for v in edge}
    for v in range(n): G.add_node(v,rim=v in rim)
    G.add_edges_from(inc)
    F={frozenset(f) for f in faces}
    group=[tuple(p[i] for i in range(n)) for p in
           nx.algorithms.isomorphism.GraphMatcher(G,G,node_match=lambda a,b:a==b).isomorphisms_iter()
           if {frozenset(p[v] for v in f) for f in faces}==F]
    remaining=np.ones(shape,dtype=np.bool_)
    flat=remaining.reshape(-1)
    done=set()
    calls=states=0
    def cover(c):
        nonlocal states
        if c in done: return
        done.add(c)
        obs=[]
        for v in range(n):
            if len(sk[v])<3: continue
            b=mask(c[j] for j in sk[v])
            for i,j in combinations(C,2):
                p=(1<<i)|(1<<j)
                if (b&p)==b: obs.append((v,p))
        # For this fixed coloring, a joint mask row supplies a subset of
        # obligations. Keep types with rows and memoize suffix joins by
        # the obligations not yet supplied, instead of assigning each
        # obligation to a face in every possible way.
        scores=[]
        ix=[]
        for e,f,ts in zip(exc,faces,types):
            local=tuple(c[v] for v in f)
            duties=[(1<<h,f.index(v),15^p) for h,(v,p) in enumerate(obs) if v in f]
            opts=[]
            idx=[]
            for j,k in enumerate(ts):
                rs=rows(k,e,local)
                if rs:
                    opts.append(maximal(sum(bit for bit,i,p in duties if row[i]&p)
                                        for row in rs))
                    idx.append(j)
            if not idx: return
            scores.append(opts); ix.append(idx)
        address=np.ix_(*ix)
        left=remaining[address]
        if not left.any(): return
        small=tuple(map(len,ix))
        full=(1<<len(obs))-1
        possible=[0]*(K+1)
        certain=[0]*(K+1)
        for j in reversed(range(K)):
            u,g=0,full
            for opts in scores[j]:
                for t in opts: u|=t; g&=t
            possible[j]=possible[j+1]|u
            certain[j]=certain[j+1]|g
        def join(j,req):
            return memo(j,req & ~certain[j])
        @lru_cache(None)
        def memo(j,req):
            nonlocal states
            states+=1
            if req==0: return True
            if req & ~possible[j]: return False
            result=np.zeros(small[j:],dtype=np.bool_)
            for i,opts in enumerate(scores[j]):
                # The row is selected once, jointly for all four corners.
                for residual in {req & ~t for t in opts}:
                    child=join(j+1,residual)
                    if child is True:
                        result[i]=True
                        break
                    if child is not False: result[i]|=child
            if result.all(): return True
            if not result.any(): return False
            return result
        ok=join(0,full)
        if ok is True: remaining[address]=False
        elif ok is not False: remaining[address]=left & ~ok
        memo.cache_clear()
    ptr=0
    while ptr<flat.size:
        ptr+=int(flat[ptr:].argmax())
        if not flat[ptr]: break
        if monotonic()-start>budget:
            print("PARTIAL",label,"uncovered",np.count_nonzero(flat),"seeds",calls,
                  "corner patterns",len(done),"suffix joins",states,flush=True)
            return
        ix=tuple(map(int,np.unravel_index(ptr,shape)))
        words=[ts[k] for ts,k in zip(types,ix)]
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
    assert not remaining.any()
    print("COMPLETE",label,"ordered minimal choices",flat.size,"uncovered",np.count_nonzero(flat),
          "group",len(group),"SAT seeds",calls,"skeleton color patterns",len(done),
          "suffix joins",states,"seconds",round(monotonic()-start,2),flush=True)

start=monotonic()
run("2x2",grid(2),25)
run("cube",cube,90)
run("2x3",grid(3),max(10,280-(monotonic()-start)))
```
