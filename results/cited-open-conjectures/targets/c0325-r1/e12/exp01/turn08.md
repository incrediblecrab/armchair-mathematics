```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd
import networkx as nx
import time

def canon(a):
    g=gcd(*a)
    if a<(0,0,0):g=-g
    return tuple(i//g for i in a) if g else a
@lru_cache(None)
def cross(a,b):
    return canon((a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]))
def on(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]==0
def lines(A):return sorted({cross(a,b) for a,b in combinations(A,2)})
def structure(A):
    G=nx.Graph()
    G.add_nodes_from(range(len(A)),color=0)
    for k,l in enumerate(lines(A)):
        F=[i for i,r in enumerate(A) if on(r,l)]
        if len(F)>2:
            G.add_node(10+k,color=1)
            G.add_edges_from((i,10+k) for i in F)
    return G
def rigidhosts():
    hosts=[((1,0,0),(0,1,0),(0,0,1),(1,1,1))]
    for n in range(5,9):
        H=[];graphs=[]
        for A in hosts:
            L=lines(A)
            for x in sorted({cross(l,k) for l,k in combinations(L,2)}-set(A)):
                X=A+(x,);g=structure(X)
                if any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["color"]==b["color"]) for h in graphs):continue
                graphs.append(g);H.append(X)
        hosts=H
        print("frame-constructible red types",n,len(H),flush=True)
    return hosts

# Unknown p is FREE, restricted to a line, or fixed at a point.
FREE=(0,())
def force(state,l):
    d,s=state
    if not d:return (1,l)
    if d==1:return state if s==l else (2,cross(s,l))
    return state if on(s,l) else None

def search(R):
    L=lines(R);D=len(L);allmask=(1<<D)-1
    clock=time.monotonic();stats=Counter()
    def mask(x):return sum(1<<j for j,l in enumerate(L) if on(x,l))
    @lru_cache(None)
    def red(l):return sum(1<<i for i,r in enumerate(R) if on(r,l))
    @lru_cache(None)
    def neighbors(x):
        # All blue points joined to x via a red rather than via p.
        V=set()
        for r in R:
            l=cross(x,r)
            if red(l).bit_count()!=1:continue
            for n in L:
                if not on(x,n):
                    v=cross(l,n)
                    if v not in R:V.add(v)
        return frozenset(V)
    def valid(state,chosen):
        if state is None:return False
        d,s=state
        if d==2:
            return s not in R and s not in chosen and not any(on(s,cross(v,r)) for r in R for v in chosen)
        if d==1:return not(any(on(r,s) for r in R) and any(on(v,s) for v in chosen))
        return True
    @lru_cache(None)
    def pair(a,b):
        l=cross(a,b)
        return red(l),l
    def trial(chosen,V,state,unsafe):
        stats["search nodes"]+=1
        if len(chosen)==11:
            cover=0
            for q in chosen:cover|=mask(q)
            if cover.bit_count()<=11:return
            for j,l in enumerate(L):
                if not cover>>j&1:
                    state=force(state,l)
                    if not valid(state,chosen):return
            stats["full nice completions (visits)"]+=1
            if unsafe==255:
                print("SURVIVOR",R,chosen,state,flush=True)
                raise RuntimeError("inspect all-unsafe completion")
            return
        need=11-len(chosen)
        if len(V)<need:return
        cand=[]
        for q in V:
            st=state;un=unsafe
            for v in chosen:
                col,l=pair(q,v)
                if col.bit_count()>1:st=None;break
                if col:un|=col
                else:
                    st=force(st,l)
                    if st is None:break
            if valid(st,chosen+(q,)):cand.append((q,st,un))
        if len(cand)<need:return
        # At most one blue can own any given red secant.
        pool=0
        for q,_,_ in cand:pool|=mask(q)
        if pool.bit_count()<need:return
        for i,(q,st,un) in enumerate(cand[:len(cand)-need+1]):
            tv=[v for v,_,_ in cand[i+1:] if not (mask(v)&mask(q))]
            trial(chosen+(q,),tv,st,un)
    anchors=sorted({cross(l,k) for l,k in combinations(L,2)}-set(R))
    for u in anchors:
        U=neighbors(u)
        # Case 1: pu has no other blue. Do not prescribe p or its red flats.
        trial((u,),sorted(U),FREE,0)
        # Case 2: choose w on pu. Some v must lie off pu, else all
        # eight reds are safe. Then v is in U and w is in neighbors(v).
        # For this forced pu every remaining blue is either in U or at
        # the intersection of pu and a red secant.
        W=set()
        for v in U:
            for w in neighbors(v):
                if w!=u and not red(cross(u,w)):W.add(w)
        stats["multi-owner anchors"]+=1
        for ell in sorted({cross(u,w) for w in W}):
            onell=sorted(w for w in W if on(w,ell))
            for i,w in enumerate(onell):
                # Include the least w on pu; any exterior point must
                # join this w via a red.
                outside=U & neighbors(w)
                if not outside:continue
                V=sorted(outside)+onell[i+1:]
                trial((u,w),V,(1,ell),0)
                stats["second-anchor branches"]+=1
    print("red =",R,"secants",D,"stats",dict(stats),"seconds",round(time.monotonic()-clock,2),flush=True)
hosts=rigidhosts()
print("secant census",sorted(Counter(len(lines(R)) for R in hosts).items()),flush=True)
for R in hosts:
    if len(lines(R))>=12:search(R)
```
