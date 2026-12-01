```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import networkx as nx

# Simple rank-three matroids, specified by their lines of size >= 3.
planes = {3: [()]}
def extend(k):
    buckets = defaultdict(list)
    reps = []
    def save(L):
        prof = tuple(sorted(tuple(sorted(B.bit_count() for B in L if B >> i & 1))
                            for i in range(k)))
        key = prof, tuple(sorted(B.bit_count() for B in L))
        G = nx.Graph()
        G.add_nodes_from((i, {'kind': 0}) for i in range(k))
        for j,B in enumerate(L,k):
            G.add_node(j,kind=1)
            G.add_edges_from((i,j) for i in range(k) if B>>i&1)
        if any(nx.is_isomorphic(G,H,node_match=lambda a,b:a==b) for H in buckets[key]):
            return
        buckets[key].append(G)
        reps.append(L)
    for L in planes[k-1]:
        pairs = [(1<<i)|(1<<j) for i,j in combinations(range(k-1),2)]
        lines = list(L)+[p for p in pairs if not any(p&B==p for B in L)]
        def gen(start,used,T):
            save(tuple(sorted([B for B in L if B not in T]+[B|(1<<(k-1)) for B in T])))
            for t in range(start,len(lines)):
                B=lines[t]
                if not B&used:gen(t+1,used|B,T+(B,))
        gen(0,0,())
    planes[k]=reps

@lru_cache(None)
def C(j):
    return tuple((-1)**i*comb(j-i,i) for i in range(j//2+1))

def verify(n,s,L,m):
    types=[0]*(n-sum(m))
    for i,h in enumerate(m):types += [1<<i]*h
    N=1<<n
    supp=[0]*N
    rk=[0]*N
    def sr(b):
        u=b.bit_count()
        if u<=2 or s<3:return min(s,u)
        return 2 if any(b&B==b for B in L) else 3
    for A in range(1,N):
        t=A&-A
        supp[A]=supp[A^t]|types[t.bit_length()-1]
        rk[A]=sr(supp[A])
    cyc=[A for A in range(1,N) if all(rk[A^1<<i]==rk[A] for i in range(n) if A>>i&1)]
    if not cyc or cyc[-1]!=N-1:return False  # dual matroid has a loop
    gs={}
    for A in cyc:
        r=A.bit_count()-rk[A]
        g=[(-1)**(r+1)*v for v in C(r-1)]
        B=(A-1)&A
        while B:
            if B in gs:
                j=r-B.bit_count()+rk[B]
                for h,b in enumerate(gs[B]):
                    for t,z in enumerate(C(j)):g[h+t]+=(-1)**(j+1)*z*b
            B=(B-1)&A
        gs[A]=g
    g=gs[N-1]
    assert g[0]>0 and min(g)>=0
    while g[-1]==0:g.pop()
    if len(g)==3:
        a,b,c=g;disc=b*b-4*a*c
    elif len(g)==4:
        a,b,c,d=g;disc=b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d
    else:disc=1
    if disc<0:
        print("FOUND",n,s,L,m,g,disc,flush=True)
        raise SystemExit
    return True

def mult(k,h):
    if not k:
        yield ()
    else:
        for i in range(1,h-k+2):
            for m in mult(k-1,h-i):yield (i,)+m
for n in range(5,10):
    for k in range(4,n+1):
        if k not in planes:extend(k)
    counts=Counter()
    for s in range(min(n-5,3)+1):
        for k in range(s,n+1):
            if s<=1 and k!=s:continue
            for L in (planes[k] if s==3 else [()]):
                for m in mult(k,n):
                    if verify(n,s,L,m):counts[n-s]+=1
    print("n",n,"simple rank-3 types",len(planes[n]),"passing expansions by rank",dict(counts),flush=True)
```
