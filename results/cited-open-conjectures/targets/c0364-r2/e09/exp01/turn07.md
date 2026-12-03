```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd
import base64, zlib

n=8
P=[(i,j) for i in range(9) for j in range(9-i)]
I=[p for p in P if min(*p,8-sum(p))>0]
idx={p:i+1 for i,p in enumerate(I)}
V=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
E={}; R=[]
for p in P:
    ring=[(p[0]+x,p[1]+y) for x,y in V]
    for k,q in enumerate(ring[:3]):
        x,y=ring[k-1],ring[k+1]
        if all(v in P for v in (q,x,y)):
            E[p,q]=E[q,p]=1<<len(R)
            R.append(tuple(idx.get(v,0) for v in (p,q,x,y)))
def edges(p): return [E.get((p,(p[0]+x,p[1]+y)),0) for x,y in V]
paths=[[(t,0) for t in range(9)],[(8-t,t) for t in range(9)],[(0,8-t) for t in range(9)]]
bd=[[sum(edges(p)) for p in path[1:-1]] for path in paths]
adj=defaultdict(list)
for p in I:
    es=edges(p)
    for k in range(6):
        a,b,c=es[k],es[(k+1)%6],es[(k+3)%6]|es[(k+4)%6]
        adj[a].append((b,c)); adj[b].append((a,c))
def close(s,t):
    todo=t&~s; s|=todo
    while todo:
        b=todo&-todo; todo-=b
        for a,c in adj[b]:
            if s&a:
                new=c&~s; s|=new; todo|=new
    return s
def bits(s):
    while s:
        b=s&-s; s-=b
        yield b.bit_length()-1
def kernel(s):
    par=list(range(22))
    def root(i):
        while i!=par[i]: par[i]=par[par[i]]; i=par[i]
        return i
    rem=[R[j] for j in bits(s)]
    while True:
        changed=False; new=[]
        for r in rem:
            a,b,c,d=map(root,r)
            if a==c or b==d: u,v=(b,d) if a==c else (a,c)
            elif a==d or b==c: u,v=(b,c) if a==d else (a,d)
            elif a==b and c==d: u,v=a,c
            else: new.append((a,b,c,d)); continue
            if u!=v: par[max(u,v)]=min(u,v); changed=True
        rem=new
        if not changed: break
    ids=[root(i) for i in range(22)]
    keys=sorted(set(ids)); H={k:[int(k==j) for j in keys[1:]] for k in keys}
    def eq(r):
        a,b,c,d=[H[ids[i]] for i in r]
        return tuple(x+y-z-w for x,y,z,w in zip(a,b,c,d))
    for r in rem:
        v=list(eq(r))
        while sum(t!=0 for t in v)>1:
            j=min((i for i in range(len(v)) if v[i]),key=lambda i:abs(v[i]))
            for i in range(len(v)):
                if i!=j and v[i]:
                    q=v[i]//v[j]
                    if q:
                        v[i]-=q*v[j]
                        for h in H.values(): h[i]-=q*h[j]
        if any(v):
            j=next(i for i,t in enumerate(v) if t)
            for h in H.values(): h.pop(j)
    if len(H[0])==3: return tuple(eq(r) for r in R)
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def neg(a): return tuple(-t for t in a)
M=range(128); rev=[int(f'{m:07b}'[::-1],2) for m in M]
base=[[close(0,sum(e for j,e in enumerate(B) if not m>>j&1)) for m in M] for B in bd]
cod=[]; top=[]; by=defaultdict(list)
for m in M:
    k=[0]+[j for j in range(1,8) if m>>(j-1)&1]+[8]
    L=[b-a for a,b in zip(k,k[1:])]
    cod.append(sum(v*(v-1)//2 for v in L)); top.append(max(L)); by[cod[-1]].append(m)
def canon(a,b,c):
    x,y,z=rev[a],rev[b],rev[c]
    return min((a,b,c),(b,c,a),(c,a,b),(z,y,x),(y,x,z),(x,z,y))
@lru_cache(None)
def profiles(F):
    T=[(i,j,k,abs(dot(cross(F[i],F[j]),F[k]))) for i,j,k in combinations(range(len(F)),3)]
    primes={p for i,j,k,d in T if d>1 for p in (2,3,5,7) if d%p==0}
    assert max((d for i,j,k,d in T),default=0)<=8
    out=[]
    for p in sorted(primes):
        for f in [(1,y,z) for y,z in product(range(p),repeat=2)]+[(0,1,z) for z in range(p)]+[(0,0,1)]:
            K=frozenset(i for i,a in enumerate(F) if dot(a,f)%p==0)
            ts=[(i,j,k) for i,j,k,d in T if d and i in K and j in K and k in K]
            if ts: out.append((K,ts))
    return out
@lru_cache(None)
def tangent(A):
    # A has rank 3, so its polar inequality cone is pointed. Every extreme
    # ray is a cross product of two independent active normals.
    positive=0
    for a,b in combinations(A,2):
        t=cross(a,b)
        if not any(t): continue
        v=[dot(r,t) for r in A]
        if min(v)>=0 or max(v)<=0:
            positive|=sum(1<<j for j,w in enumerate(v) if w)
    return positive==(1<<len(A))-1
def find(pat,allfaces=False):
    s=close(0,base[0][pat[0]]|base[1][pat[1]]|base[2][pat[2]])
    rows=kernel(s)
    if rows is None: return None
    groups=defaultdict(list); nz=0
    for i,a in enumerate(rows):
        if any(a): groups[max(a,neg(a))].append(1<<i); nz|=1<<i
    F=tuple(sorted(groups)); G=[groups[a] for a in F]
    gap=[e for i,m in enumerate(pat) for j,e in enumerate(bd[i]) if m>>j&1]
    @lru_cache(None)
    def single(a): return close(s,a)
    @lru_cache(None)
    def pair(a,b): return close(single(a),b)
    def ok(t,forbid): return not(t&forbid) and not any(t&e==e for e in gap)
    seen=set(); faces=[]
    for K,triples in profiles(F):
        forbid=sum(sum(G[i]) for i in range(len(F)) if i not in K)
        A={i:[a for a in G[i] if ok(single(a),forbid)] for i in K}
        for i,j,k in triples:
            for a,b in product(A[i],A[j]):
                t=pair(a,b)
                if not ok(t,forbid): continue
                for c in A[k]:
                    z=close(t,c)
                    if z in seen or not ok(z,forbid): continue
                    seen.add(z)
                    if tangent(tuple(sorted({rows[l] for l in bits(z&nz)}))):
                        faces.append(z)
                        if not allfaces: return faces
    return faces

stats=Counter(); surviving=[]; fc=Counter()
for a,b in product(M,repeat=2):
    for c in by[18-cod[a]-cod[b]]:
        p=(a,b,c); q=canon(rev[a],rev[b],rev[c])
        if p!=canon(*p) or p>q or max(top[a]+top[b],top[a]+top[c],top[b]+top[c])>8: continue
        f=find(p)
        if f==[]: stats['integral vertices in first orientation']+=1; continue
        h=find(q) if p!=q else f
        if h==[]: stats['integral vertices in second orientation']+=1; continue
        if h is None and f is None: stats['larger generic dimension']+=1; continue
        ff=find(p,True) if f is not None else None
        hh=find(q,True) if p!=q and h is not None else (ff if q==p else None)
        v,r=min([(len(v),r) for v,r in ((ff,p),(hh,q)) if v is not None])
        surviving.append(r); fc[v]+=1
print("class counts",dict(stats),"remaining",len(surviving))
print("number of locally consistent tight closures with full-dimensional tangent cone, best orientation:",sorted(fc.items()))
print("remaining oriented representatives, consecutive 3-byte records (zlib/base85):")
print(base64.b85encode(zlib.compress(bytes(x for p in surviving for x in p),9)).decode())
```
