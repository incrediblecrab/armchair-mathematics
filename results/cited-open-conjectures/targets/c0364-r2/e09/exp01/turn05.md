```python
from itertools import product, combinations
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
from time import monotonic
from shutil import which
from importlib.util import find_spec

print("exact solver availability:", {k:bool(find_spec(k)) for k in ("z3","pysat","PyNormaliz")}, {k:which(k) for k in ("z3","normaliz","g++")}, flush=True)
n=8
P=[(i,j) for i in range(n+1) for j in range(n+1-i)]
I=[p for p in P if min(*p,n-sum(p))>0]
ix={p:k+1 for k,p in enumerate(I)}
V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
E={}; R=[]
for p in P:
    ring=[(p[0]+x,p[1]+y) for x,y in V]
    for j,q in enumerate(ring[:3]):
        x,y=ring[j-1],ring[j+1]
        if all(t in P for t in (q,x,y)):
            E[p,q]=E[q,p]=1<<len(R)
            R.append(tuple(ix.get(t,0) for t in (p,q,x,y)))
paths=[[(t,0) for t in range(n+1)],[(n-t,t) for t in range(n+1)],[(0,n-t) for t in range(n+1)]]
bd=[[sum(E.get((p,(p[0]+x,p[1]+y)),0) for x,y in V) for p in path[1:-1]] for path in paths]
adj=defaultdict(list)
for p in I:
    es=[E[p,(p[0]+x,p[1]+y)] for x,y in V]
    for j in range(6):
        a,b,c=es[j],es[(j+1)%6],es[(j+3)%6]|es[(j+4)%6]
        adj[a].append((b,c)); adj[b].append((a,c))
def close(s,t):
    todo=t&~s; s|=todo
    while todo:
        b=todo&-todo; todo-=b
        for a,c in adj[b]:
            if s&a:
                t=c&~s; todo|=t; s|=t
    return s
def bits(s):
    while s:
        b=s&-s; s-=b
        yield b.bit_length()-1
def kernel(s):
    par=list(range(1+len(I)))
    def root(i):
        while par[i]!=i: par[i]=par[par[i]]; i=par[i]
        return i
    rem=[R[j] for j in bits(s)]
    while True:
        new=[]; changed=False
        for rr in rem:
            a,b,c,d=map(root,rr)
            if a==c or b==d: u,v=(b,d) if a==c else (a,c)
            elif a==d or b==c: u,v=(b,c) if a==d else (a,d)
            elif a==b and c==d: u,v=a,c
            else: new.append((a,b,c,d)); continue
            if u!=v: par[max(u,v)]=min(u,v); changed=True
        rem=new
        if not changed: break
    ids=[root(i) for i in range(len(par))]
    keys=sorted(set(ids)); idx={k:i for i,k in enumerate(keys)}
    k=len(keys)-1
    H=[[int(t==j) for j in range(1,k+1)] for t in range(k+1)]
    def eq(rr):
        a,b,c,d=[H[idx[ids[i]]] for i in rr]
        return tuple(x+y-z-w for x,y,z,w in zip(a,b,c,d))
    for rr in rem:
        v=list(eq(rr))
        while sum(t!=0 for t in v)>1:
            u=min((i for i in range(len(v)) if v[i]),key=lambda i:abs(v[i]))
            for i in range(len(v)):
                if i!=u and v[i]:
                    q=v[i]//v[u]
                    if q:
                        v[i]-=q*v[u]
                        for h in H: h[i]-=q*h[u]
        if any(v):
            u=next(i for i,t in enumerate(v) if t)
            for h in H: h.pop(u)
    if len(H[0])==3: return tuple(eq(r) for r in R)
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
M=range(128); rev=[int(f'{m:07b}'[::-1],2) for m in M]
cod=[]; top=[]; by=defaultdict(list)
for m in M:
    k=[0]+[j for j in range(1,8) if m>>(j-1)&1]+[8]
    L=[b-a for a,b in zip(k,k[1:])]
    cod.append(sum(v*(v-1)//2 for v in L)); top.append(max(L)); by[cod[-1]].append(m)
base=[[close(0,sum(e for j,e in enumerate(B) if not m>>j&1)) for m in M] for B in bd]
def canon(a,b,c):
    x,y,z=rev[a],rev[b],rev[c]
    return min((a,b,c),(b,c,a),(c,a,b),(z,y,x),(y,x,z),(x,z,y))
classes=[]
for a,b in product(M,repeat=2):
    for c in by[18-cod[a]-cod[b]]:
        p=(a,b,c); q=canon(rev[a],rev[b],rev[c])
        if p==canon(*p) and p<=q and max(top[a]+top[b],top[a]+top[c],top[b]+top[c])<=8:
            classes.append((p,q))
@lru_cache(None)
def profiles(F):
    primes=set()
    for a,b,c in combinations(F,3):
        d=abs(dot(cross(a,b),c))
        if d>1:
            primes.update(t for t in (2,3,5,7) if d%t==0)
            assert all(d%t for t in range(11,d+1) if all(t%u for u in range(2,int(t**.5)+1)))
    out=[]
    for p in sorted(primes):
        for f in [(1,y,z) for y,z in product(range(p),repeat=2)]+[(0,1,z) for z in range(p)]+[(0,0,1)]:
            K=tuple(i for i,a in enumerate(F) if dot(a,f)%p==0)
            triples=tuple(t for t in combinations(K,3) if dot(cross(F[t[0]],F[t[1]]),F[t[2]]))
            if triples: out.append((p,f,K,triples))
    return out
def screen(pat):
    s=close(0,base[0][pat[0]]|base[1][pat[1]]|base[2][pat[2]])
    rows=kernel(s)
    if rows is None: return 'higher',None
    groups=defaultdict(list)
    for i,a in enumerate(rows):
        if any(a): groups[max(a,tuple(-v for v in a))].append(1<<i)
    F=tuple(sorted(groups))
    proj=profiles(F)
    if not proj: return 'unimodular',None
    gap=[e for i,m in enumerate(pat) for j,e in enumerate(bd[i]) if m>>j&1]
    G=[groups[a] for a in F]
    @lru_cache(None)
    def single(a): return close(s,a)
    @lru_cache(None)
    def pair(a,b): return close(single(a),b)
    def allowed(t,forbid):
        return not t&forbid and not any(t&e==e for e in gap)
    for prime,f,K,triples in proj:
        forbid=sum(sum(G[i]) for i in range(len(F)) if i not in K)
        A={i:[a for a in G[i] if allowed(single(a),forbid)] for i in K}
        for i,j,k in triples:
            for a,b in product(A[i],A[j]):
                t=pair(a,b)
                if allowed(t,forbid):
                    for c in A[k]:
                        v=close(t,c)
                        if allowed(v,forbid): return 'pending',(prime,f,tuple(bits(a|b|c)))
    return 'tight-closure',None
import random
random.Random(8).shuffle(classes)
start=monotonic(); stats=Counter(); ex={}
for count,(p,q) in enumerate(classes,1):
    r,w=screen(p)
    if p!=q and r in ('pending','higher'):
        t,z=screen(q)
        if t in ('unimodular','tight-closure') or r=='higher': r,w=t,z
    stats[r]+=1; ex.setdefault(r,(p,q,w))
    if count%2000==0: print(count,dict(stats),round(monotonic()-start,1),flush=True)
    if monotonic()-start>252: break
print("processed",count,"of",len(classes),"classes",dict(stats),"examples",ex)
```
