```python
import os, tempfile, shutil
work = tempfile.mkdtemp(prefix="randic_chain_")
module = r'''
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
import networkx as nx

def edge(u,v,l):
    return min(u,v),max(u,v),l

def degrees(E):
    d=[0]*(1+max(v for u,v,l in E))
    for u,v,l in E:
        d[u]+=1; d[v]+=1
    return d

@lru_cache(maxsize=60000)
def canon(E):
    d=degrees(E)
    adj=[[] for _ in d]
    for u,v,l in E:
        adj[u].append((v,l)); adj[v].append((u,l))
    def rank(keys):
        tab={k:i for i,k in enumerate(sorted(set(keys)))}
        return tuple(tab[k] for k in keys)
    def visit(c):
        while True:
            z=rank([(c[i],tuple(sorted((l,c[j]) for j,l in a))) for i,a in enumerate(adj)])
            if len(set(z))==len(set(c)): break
            c=z
        c=z
        if len(set(c))==len(c):
            return tuple(sorted(edge(c[u],c[v],l) for u,v,l in E))
        groups=defaultdict(list)
        for i,k in enumerate(c): groups[k].append(i)
        group=min((len(g),k,g) for k,g in groups.items() if len(g)>1)[2]
        return min(visit(c[:i]+(max(c)+1,)+c[i+1:]) for i in group)
    return visit(rank(d))

def reduce_child(E):
    d=degrees(E)
    for i,di in enumerate(d):
        if di!=2: continue
        take=[e for e in E if i in e[:2]]
        if len(take)!=2: return None  # pure cycle
        (a,b,l),(x,y,k)=take
        E.remove(take[0]); E.remove(take[1])
        E.append(edge(a+b-i,x+y-i,l+k))
    if any(not (3<=l<=4 if u==v else 1<=l<=3) for u,v,l in E): return None
    direct=[(u,v) for u,v,l in E if l==1]
    if len(direct)!=len(set(direct)): return None
    ids={v:i for i,v in enumerate(sorted({x for u,v,l in E for x in (u,v)}))}
    return tuple(sorted((ids[u],ids[v],l) for u,v,l in E))

@lru_cache(None)
def parts(loop,l,k):
    # A reduced ordinary 1-edge has no longer preimage: even/odd long
    # chains reduce to length 2/3, and long loops to length 4/3.
    return tuple(p for p in product(range(1,4),repeat=k+1)
                 if sum(p)>=l and (sum(p)-l)%2==0 and (l!=1 or sum(p)==1))

def children(E,D):
    d=degrees(E); h=len(d)
    loc=[i for i in range(h) if d[i]<D]+[~j for j in range(len(E))]
    for a,b in combinations_with_replacement(loc,2):
        if a==b and a>=0: continue
        marks=defaultdict(list)
        verts=[a,b]; fresh=h
        for i,x in enumerate(verts):
            if x<0:
                verts[i]=fresh; marks[~x].append(fresh); fresh+=1
        base=[e for j,e in enumerate(E) if j not in marks]+[edge(*verts,1)]
        variants=[]
        for j,vs in marks.items():
            u,v,l=E[j]; nodes=[u,*vs,v]
            variants.append([tuple(edge(x,y,k) for x,y,k in zip(nodes,nodes[1:],p))
                             for p in parts(u==v,l,len(vs))])
        for vs in product(*variants):
            K=reduce_child(base+[e for chain in vs for e in chain])
            if K is not None: yield K

def expanded(E):
    h=len(degrees(E)); n=h+sum(l-1 for u,v,l in E)
    A=[0]*n
    for u,v,l in E:
        for i in range(l-1):
            A[u]|=1<<h; A[h]|=1<<u; u=h; h+=1
        A[u]|=1<<v; A[v]|=1<<u
    return A

def bfs_b(E,B):
    A=expanded(E); n=len(A); r=n; allv=(1<<n)-1
    for i in sorted(range(n),key=lambda j:-A[j].bit_count()):
        front=seen=1<<i; dist=0
        while seen!=allv and dist<r:
            nxt=0
            while front:
                bit=front&-front; front-=bit; nxt|=A[bit.bit_length()-1]
            front=nxt&~seen; seen|=front; dist+=1
        r=min(r,dist)
        if n-2*r>B: return None
    return n-2*r

def profile(E):
    d=degrees(E); c=Counter()
    for u,v,l in E:
        if l==1: c[d[u]*d[v]]+=1
        else:
            c[2*d[u]]+=1; c[2*d[v]]+=1
            if l>2: c[4]+=l-2
    return c

def search(B):
    D=B+2
    levels=defaultdict(set); known=set()
    counts=Counter(); profiles=defaultdict(set); shapes=defaultdict(set)
    near=defaultdict(dict)
    def insert(K,q):
        if K in known: return
        b=bfs_b(K,B)
        if b is None: return
        C=canon(K)
        if C in known: return
        known.add(C); levels[q].add(C)
        if not q: return
        n=len(degrees(C))+sum(l-1 for u,v,l in C)
        P=tuple(sorted(profile(C).items()))
        r=(n-b)//2
        Q=10**12
        lower=sum(k*isqrt(Q*Q//x) for x,k in P)
        assert lower>=Q*r or all(isqrt(x)**2==x for x,k in P)
        if lower<Q*r:
            from fractions import Fraction
            assert sum(Fraction(k,isqrt(x)) for x,k in P)>=r
        counts[b]+=1; profiles[b].add((r,P))
        shapes[b].add(canon(tuple((u,v,1) for u,v,l in C)))
        if b not in near or lower-Q*r<=near[b]['upper']:
            upper=lower-Q*r+sum(k for x,k in P)
            if b not in near or upper<near[b]['lower']:
                near[b]={'lower':lower-Q*r,'upper':upper,'w':{}}
            near[b]['w'][(r,P)]=C
    for h in range(2,2*D-1):
        for T in nx.nonisomorphic_trees(h):
            ds=dict(T.degree())
            if 2 in ds.values() or max(ds.values())>D or sum(v==1 for v in ds.values())>D: continue
            for lens in product((1,2,3),repeat=h-1):
                insert(tuple(sorted(edge(u,v,l) for (u,v),l in zip(T.edges(),lens))),0)
    # From a pure cycle, adding one edge is possible exactly for these
    # reduced theta graphs (the chord cannot duplicate a cycle edge).
    for x,y in combinations_with_replacement((2,3),2):
        insert(((0,1,1),(0,1,x),(0,1,y)),2)
    q=0
    while levels.get(q) or q<=2:
        for E in levels.pop(q,set()):
            for K in set(children(E,D)): insert(K,q+1)
        q+=1
    print("B",B,"non-pure cyclic representatives",sorted(counts.items()),
          "kernel shapes by b",sorted((k,len(s)) for k,s in shapes.items()),flush=True)
    for k in sorted(near):
        print("b",k,"minimum contenders (radius,degree-product counts):",
              list(near[k]['w'].items())[:3],flush=True)
    return known
'''
with open(os.path.join(work,"kern.py"),"x") as f: f.write(module)
import sys
sys.path.insert(0,work)
from kern import search
print("work",work,"C++",shutil.which("g++"),"geng",shutil.which("geng"),flush=True)
for B in (1,2):
    K=search(B)
    print("all non-pure representatives including trees",len(K),flush=True)
```
