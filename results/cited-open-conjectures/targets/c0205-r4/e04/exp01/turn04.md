```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, product
from math import factorial, prod
import base64, hashlib, json, time, zlib
import networkx as nx
import numpy as np

profiles = [(0,4,7,3,10),(0,5,6,3,9),(0,5,6,3,10),
            (0,5,6,4,10),(1,5,5,2,11)]
expected = [(73,1404928),(194,5400000),(132,4050000),
            (132,4050000),(4835,41990400)]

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
            A=[i for i in G if c[i]==0]; B=[i for i in G if c[i]==1]
            if marked and (len(A),len(B))!=(6,6):
                continue
            marks=[(u,v) for u,v in product(A,B) if v not in G[u]] if marked else [(None,None)]
            for u,v in marks:
                d=c.copy()
                if marked:
                    d[u],d[v]=2,3
                out.add(min(root(G,d,i,None) for i in centers))
    return sorted(out)

@cache
def parts(t):
    return (int(t[0]%2==0)+sum(parts(x)[0] for x in t[1]),
            int(t[0]%2==1)+sum(parts(x)[1] for x in t[1]))

@cache
def forests(r,p,q,h):
    n=11+r
    keys=([(k,) for k in stock(n,bool(r))] if h==n-1 else
          [(a,b) for i in range(1,n//2+1)
           for a,b in product(stock(i,False),stock(n-i,False))
           if i!=n-i or a<=b])
    rows=[]
    for ks in keys:
        if sum(parts(t)[0] for t in ks)!=q+r:
            continue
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
    assert len(set(e for e,m in rows))==len(rows)
    return sorted(rows)

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

def precompute(r,p,q,l,h):
    P=(1<<p)-1; Q=((1<<q)-1)<<p; C=P|(r<<10); T=Q|(r<<10)
    cuts=[(x,2047^s^x) for s in range(2048) if s.bit_count()==2
          for x in range(1,2048) if not x&s and 2<=x.bit_count()<=7]
    x,y=np.array(cuts,dtype=np.int32).T
    pc=np.array([i.bit_count() for i in range(2048)],dtype=np.int32)
    def inside(mask,i): return (mask&(1<<i))!=0
    def avail(i,pool,outgoing):
        a,b=(x,y) if outgoing else (y,x)
        return (pool&~(1<<i)).bit_count()-inside(a,i)*pc[b&pool]
    lightmax=l-(3-r)+1
    ok=np.ones(len(x),dtype=bool)
    for verts,pool,other,total,going in [
        (range(p),C,Q,3*p-l,True),(range(p,p+q),T,P,3*q-l,False)]:
        cap=np.zeros(len(x),dtype=np.int32)
        for v in verts:
            n=avail(v,pool,going)
            ok &= (n+np.minimum(lightmax,avail(v,other,going))>=3)
            cap+=np.minimum(n,3)
        ok &= (cap>=total)
    x,y=x[ok],y[ok]
    tails=[v for v in range(11) if T>>v&1]
    heads=[v for v in range(11) if C>>v&1]
    cross={(u,v):bits(inside(x,u)&inside(y,v)) for u,v in product(tails,heads) if u!=v}
    dc={(v,d):bits(avail(v,P,False)+d>=4) for v in heads for d in range(8)}
    dt={(v,d):bits(avail(v,Q,True)+d>=4) for v in tails for d in range(8)}
    return x.tolist(),y.tolist(),tails,heads,cross,dc,dt,P,Q

def masklist(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def local_cnf(dom,pool,need):
    # State (i,m): the first i witnesses have disjoint projected sides, with union m.
    # An assignment must extend some state at each level, starting with (0,0).
    layers=[{0:1}]; clauses=[[1]]; top=1
    for choices in sorted(dom,key=len):
        nxt={}
        for m,v in layers[-1].items():
            targets={m|b for b in choices if not m&b}
            row=[-v]
            for t in sorted(targets):
                if t not in nxt:
                    top+=1;nxt[t]=top
                row.append(nxt[t])
            clauses.append(row)
        layers.append(nxt)
        if not nxt: break
    if len(layers)==len(dom)+1:
        for m,v in layers[-1].items():
            if (pool&~m).bit_count()>=need:
                return None
            clauses.append([-v])
    return clauses

def check_empty_rup(F):
    # Check the proof consisting solely of the empty clause, without a SAT solver.
    if any(not c for c in F): return True
    occur=defaultdict(list)
    left=[len(c) for c in F]
    for i,c in enumerate(F):
        for v in c: occur[v].append(i)
    queue=deque(c[0] for c in F if len(c)==1)
    true=set()
    while queue:
        v=queue.popleft()
        if -v in true: return True
        if v in true: continue
        true.add(v)
        for i in occur[-v]:
            left[i]-=1
            if left[i]>1: continue
            c=F[i]
            if any(w in true for w in c): continue
            rem=[w for w in c if -w not in true]
            if not rem: return True
            assert len(rem)==1
            queue.append(rem[0])
    return False

def certify(prof,E,pre):
    r,p,q,l,h=prof
    xs,ys,tails,heads,cross,dc,dt,P,Q=pre
    head=[[i for i,(u,v) in enumerate(E) if v==w] for w in range(11)]
    tail=[[i for i,(u,v) in enumerate(E) if u==w] for w in range(11)]
    good=(1<<len(xs))-1
    for w in heads:
        d=len(head[w])
        if d>4+h-l-p-4*r: good=0
        else: good &= dc[w,d]
    for w in tails:
        d=len(tail[w])
        if d>4+h-l-q-4*r: good=0
        else: good &= dt[w,d]
    single=[]
    for e in E:
        z=good&cross[e]
        for f in E:
            if f!=e: z &= ~cross[f]
        single.append(z)
    for i,z in enumerate(single):
        if not z:
            F=local_cnf([set()],0,0)
            assert check_empty_rup(F)
            return i,len(F)
    for w in range(11):
        for ishead,group in [(True,head[w]),(False,tail[w])]:
            if len(group)<2: continue
            side=xs if ishead else ys
            opts=[{side[j] for j in masklist(single[i])} for i in group]
            pool=(P if ishead else Q)&~(1<<w)
            F=local_cnf(opts,pool,max(0,4-len(group)))
            if F is not None:
                assert check_empty_rup(F)
                return (16 if ishead else 32)+w,len(F)
    return 255,0

for idx,prof in enumerate(profiles):
    t=time.monotonic();r,p,q,l,h=prof
    rows=forests(r,p,q,h)
    assert (len(rows),sum(m for E,m in rows))==expected[idx]
    pre=precompute(*prof)
    docket=bytearray(); counts=Counter(); weights=Counter(); sizes=[]
    for E,m in rows:
        code,nclauses=certify(prof,E,pre)
        docket.append(code)
        tag="single" if code<16 else "local" if code<255 else "needs_joint"
        counts[tag]+=1;weights[tag]+=m;sizes.append(nclauses)
    # Portable proof index in lexicographic forest order. Every certified CNF has
    # the identical one-line RUP trace "0"; no filesystem persistence is required.
    print(idx,"counts",dict(counts),"labeled",dict(weights),"largest CNF",max(sizes),
          "seconds",round(time.monotonic()-t,2),flush=True)
    print("index-zlib-b85",base64.b85encode(zlib.compress(docket,9)).decode(),
          "forest-sha",hashlib.sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest(),
          flush=True)
```
