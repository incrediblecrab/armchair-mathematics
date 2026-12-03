```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import product
from math import factorial, prod, comb
import hashlib, json
import networkx as nx
import numpy as np

# Make a portable second proof set: every per-class CNF has the SAME RUP
# proof, "0\n". The CNFs are regenerated below, not fetched from scratch storage.
profiles = [(0,4,7,3,10),(0,5,6,3,9),(0,5,6,3,10),
            (0,5,6,4,10),(1,5,5,2,11)]
V = range(11)
U = 2047
members = [tuple(i for i in V if m>>i&1) for m in range(2048)]

def root(G,c,v,parent):
    return c[v],tuple(sorted(root(G,c,w,v) for w in G[v] if w!=parent))

@cache
def aut(t):
    return prod(map(aut,t[1]))*prod(factorial(i) for i in Counter(t[1]).values())

@cache
def stock(n,marked):
    out=set()
    for G in ([nx.empty_graph(1)] if n==1 else nx.nonisomorphic_trees(n)):
        centers=nx.center(G)
        b=nx.bipartite.color(G)
        for flip in (0,1):
            c=[b[i]^flip for i in range(n)]
            A=[i for i in G if not c[i]]
            B=[i for i in G if c[i]]
            if marked and (len(A),len(B))!=(6,6): continue
            marks=[(u,v) for u,v in product(A,B) if v not in G[u]] if marked else [(None,None)]
            for u,v in marks:
                d=c.copy()
                if marked: d[u],d[v]=2,3
                out.add(min(root(G,d,i,None) for i in centers))
    return sorted(out)

@cache
def ntails(t):
    return int(t[0]%2==0)+sum(map(ntails,t[1]))

@cache
def forests(r,p,q,h):
    n=11+r
    keys=([(k,) for k in stock(n,bool(r))] if h==n-1 else
          [(a,b) for i in range(1,n//2+1)
           for a,b in product(stock(i,False),stock(n-i,False))
           if i!=n-i or a<=b])
    rows=[]
    for ks in keys:
        if sum(map(ntails,ks))!=q+r: continue
        labels=[p,0]; E=[]
        def visit(t):
            c,ch=t
            if c>=2: u=10
            else:
                u=labels[c];labels[c]+=1
            for subtree in ch:
                v=visit(subtree)
                E.append((v,u) if c%2 else (u,v))
            return u
        for t in ks: visit(t)
        a=prod(map(aut,ks))*prod(factorial(v) for v in Counter(ks).values())
        m,rem=divmod(factorial(p)*factorial(q),a)
        assert not rem and len(E)==h and all(u!=v for u,v in E)
        rows.append((tuple(sorted(E)),m))
    def tree(a,b):
        return int(a+b==1) if not a*b else a**(b-1)*b**(a-1)
    a,b=q+r,p+r
    total=(tree(a,b)*(a*b-r*h)//(a*b) if h==n-1 else
           sum(comb(a,i)*comb(b,j)*tree(i,j)*tree(a-i,b-j)
               for i in range(a+1) for j in range(b+1))//2)
    assert sum(m for _,m in rows)==total
    return sorted(rows)

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def precompute(r,p,q,l,h):
    P=(1<<p)-1; Q=((1<<q)-1)<<p; C=P|(r<<10); T=Q|(r<<10)
    cuts=[(x,U^s^x) for s in range(2048) if s.bit_count()==2
          for x in range(1,2048) if not x&s and 2<=x.bit_count()<=7]
    x,y=np.array(cuts,dtype=np.int32).T
    pc=np.array([i.bit_count() for i in range(2048)])
    def avail(i,pool,outgoing):
        a,b=(x,y) if outgoing else (y,x)
        return (pool&~(1<<i)).bit_count()-((a&(1<<i))!=0)*pc[b&pool]
    ok=np.ones(len(x),dtype=bool)
    for verts,pool,other,total,going in [
        (members[P],C,Q,3*p-l,True),(members[Q],T,P,3*q-l,False)]:
        cap=np.zeros(len(x),dtype=int)
        for v in verts:
            n=avail(v,pool,going)
            ok &= (n+np.minimum(l-2+r,avail(v,other,going))>=3)
            cap+=np.minimum(n,3)
        ok &= cap>=total
    x,y=x[ok],y[ok]
    cross={(u,v):packed(((x>>u)&(y>>v)&1)!=0)
           for u,v in product(members[T],members[C]) if u!=v}
    dc={(v,d):packed(avail(v,P,False)+d>=4)
        for v in members[C] for d in range(12)}
    dt={(v,d):packed(avail(v,Q,True)+d>=4)
        for v in members[T] for d in range(12)}
    return x.tolist(),y.tolist(),cross,dc,dt,P,Q,C,T

def indexes(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w ^= b

def domains(prof,pre,E):
    r,p,q,l,h=prof; x,y,cross,dc,dt,P,Q,C,T=pre
    good=(1<<len(x))-1
    for v in members[C]:
        d=sum(j==v for i,j in E)
        if d>4+h-l-p-4*r: good=0
        good &= dc[v,d]
    for u in members[T]:
        d=sum(i==u for i,j in E)
        if d>4+h-l-q-4*r: good=0
        good &= dt[u,d]
    seen=multi=0
    for e in E:
        multi |= seen&cross[e]; seen |= cross[e]
    return [good&cross[e]&~multi for e in E]

def refuted(F):
    # Independent generic unit propagation; no solver, branching, or extra lemmas
    # inside the checker. A conflict verifies the one-line RUP trace "0".
    if any(not c for c in F): return True
    occ=defaultdict(list); left=[len(c) for c in F]
    for i,c in enumerate(F):
        for v in c: occ[v].append(i)
    queue=deque(c[0] for c in F if len(c)==1); true=set()
    while queue:
        v=queue.popleft()
        if -v in true: return True
        if v in true: continue
        true.add(v)
        for i in occ[-v]:
            left[i]-=1
            if left[i]>1: continue
            if any(w in true for w in F[i]): continue
            rem=[w for w in F[i] if -w not in true]
            if not rem: return True
            assert len(rem)==1
            queue.append(rem[0])
    return False

def obligation(E,opts,P,Q,rt,deep):
    # At a common tail, head-sides are disjoint; at a common head, tail-sides
    # are disjoint (paper, Lemma 2.1). None of these sides may contain a
    # nonheavy neighbor in the required direction.
    adj=defaultdict(list)
    for i,(u,v) in enumerate(E):
        adj[u].append((11+v,i)); adj[11+v].append((u,i))
    children={}
    def orient(v,parent):
        a=sorted(((w,e) for w,e in adj[v] if w!=parent),
                 key=lambda we:(len(opts[we[1]]),we))
        children[v]=a
        if deep:
            for w,e in a: orient(w,v)
    orient(rt,-1)
    F=[]; top=0
    def new():
        nonlocal top
        top+=1
        return top
    @cache
    def state(v,i,used):
        z=new()
        if i==len(children[v]):
            pool=(P if v>=11 else Q)&~(1<<(v%11))
            if (pool&~used).bit_count()<4-len(adj[v]): F.append([-z])
            return z
        w,e=children[v][i]
        choices={(x,y) if v>=11 else (y,x) for x,y in opts[e]}
        if not deep:
            targets=sorted({b for b,c in choices if not used&b})
            F.append([-z]+[state(v,i+1,used|b) for b in targets])
        else:
            row=[-z]
            for b,c in sorted(choices):
                if used&b: continue
                t=new(); row.append(t)
                F.append([-t,state(v,i+1,used|b)])
                F.append([-t,state(w,0,c)])
            F.append(row)
        return z
    F.append([state(rt,0,0)])
    return F

def certificate(prof,pre,E):
    r,p,q,l,h=prof; xs,ys,cross,dc,dt,P,Q,C,T=pre
    ds=domains(prof,pre,E)
    if 0 in ds: return ("empty",ds.index(0)),[[]]
    opts=[[(xs[j],ys[j]) for j in indexes(z)] for z in ds]
    vs=sorted(set(u for u,v in E)|set(11+v for u,v in E))
    for v in vs:
        deg=sum(v in (u,11+w) for u,w in E)
        if deg<2: continue
        F=obligation(E,opts,P,Q,v,False)
        if refuted(F): return ("star",v),F
    # Only needed for two classes with the weaker individual-cut filters.
    # Preserve the heavy-degree excess budget over the WHOLE partition.
    dhi=Counter(v for u,v in E); dho=Counter(u for u,v in E)
    def enough(x,y):
        inc=sum(min(4+h-l-p-4*r-dhi[v],
                    (P&~(1<<v)&(~x if y>>v&1 else U)).bit_count()) for v in members[C])
        out=sum(min(4+h-l-q-4*r-dho[u],
                    (Q&~(1<<u)&(~y if x>>u&1 else U)).bit_count()) for u in members[T])
        return inc>=3*p-l and out>=3*q-l
    opts=[[a for a in opt if enough(*a)] for opt in opts]
    if [] in opts: return ("sum-empty",opts.index([])),[[]]
    for v in vs:
        F=obligation(E,opts,P,Q,v,False)
        if refuted(F): return ("sum-star",v),F
    seen=set()
    for v in vs:
        if v in seen: continue
        component={v}
        while True:
            nxt=component|{u for u,w in E if w+11 in component}|{w+11 for u,w in E if u in component}
            if nxt==component: break
            component=nxt
        seen|=component
        F=obligation(E,opts,P,Q,v,True)
        if refuted(F): return ("tree",v),F
    raise AssertionError(("unproved",prof,E))

def raw(x): return json.dumps(x,separators=(",",":")).encode()
grand=hashlib.sha256()
for i,prof in enumerate(profiles):
    r,p,q,l,h=prof; pre=precompute(*prof); rows=forests(r,p,q,h)
    tally=Counter(); weighted=Counter(); manifest=hashlib.sha256(); largest=0
    for j,(E,m) in enumerate(rows):
        tag,F=certificate(prof,pre,E)
        assert refuted(F),(i,j)
        sha=hashlib.sha256(raw(F)).hexdigest()
        manifest.update(raw((E,m,tag,sha))+b"\n")
        tally[tag[0]]+=1; weighted[tag[0]]+=m; largest=max(largest,len(F))
        if tag[0] not in ("star","empty"):
            print("exception",i,j,"heavy arcs",E,"labelings",m,"obstruction",tag,
                  "CNF clauses",len(F),"CNF sha256",sha,flush=True)
    grand.update(manifest.digest())
    print(i,"classes",dict(tally),"labeled",dict(weighted),"largest CNF",largest,
          "manifest",manifest.hexdigest(),flush=True)
print("portable RUP proof for every regenerated CNF:",repr("0\n"),
      "combined manifest",grand.hexdigest())
```
