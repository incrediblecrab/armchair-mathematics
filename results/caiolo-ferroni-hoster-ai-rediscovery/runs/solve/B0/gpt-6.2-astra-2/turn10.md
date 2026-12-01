```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb
import networkx as nx

# Simple rank-at-most-three geometries, recorded by lines with >=3 points.
def extend(k,old):
    pairs={3<<0} if False else {(1<<i)|(1<<j) for i in range(k) for j in range(i)}
    lines=list(old)+[p for p in pairs if not any((p&l)==p for l in old)]
    def walk(i,used,chosen):
        yield tuple(sorted((set(old)-set(chosen))|{p|1<<k for p in chosen}))
        for t in range(i,len(lines)):
            p=lines[t]
            if not used&p:yield from walk(t+1,used|p,chosen+(p,))
    yield from walk(0,0,())
def graph(k,ls):
    G=nx.Graph()
    G.add_nodes_from(range(k),p=1)
    for j,l in enumerate(ls,k):
        G.add_node(j,p=0)
        G.add_edges_from((i,j) for i in range(k) if l>>i&1)
    return G
geo=[[()]]
eq=nx.algorithms.isomorphism.categorical_node_match('p',None)
for k in range(8):
    pool=defaultdict(list); seen=set()
    for ls in geo[-1]:
        for a in extend(k,ls):
            if a in seen:continue
            seen.add(a); G=graph(k+1,a)
            key=tuple(sorted(a.bit_count() for a in a)),tuple(sorted(tuple(sorted(G.degree(j) for j in G[i])) for i in range(k+1)))
            if any(nx.is_isomorphic(G,B,node_match=eq) for _,B in pool[key]):continue
            pool[key].append((a,G))
    geo.append([a for group in pool.values() for a,_ in group])
print("simple candidates by size",list(map(len,geo)),flush=True)
def comps(n,k):
    if k==0:
        if n==0:yield ()
        return
    for i in range(1,n-k+2):
        for tail in comps(n-i,k-1):yield (i,)+tail
def cert(mults,loops,ls,d):
    k=len(mults);n=sum(mults)+loops;r=n-d;E=(1<<n)-1
    def rk(s):
        v=s.bit_count()
        return min(d,v) if v<3 or d<3 else 3-int(any((s&l)==s for l in ls))
    supp=[0]*(E+1);p=0;labels=[]
    for i,m in enumerate(mults):labels += [1<<i]*m
    labels += [0]*loops
    for s in range(1,E+1):
        a=s&-s;supp[s]=supp[s^a]|labels[a.bit_length()-1]
    ranks=[s.bit_count()+rk(supp[E^s])-d for s in range(E+1)]
    f=[s for s in range(E+1) if all(ranks[s|1<<j]!=ranks[s] for j in range(n) if not s>>j&1)]
    F={};h=[0]*(r+1)
    for t in f:
        # Accumulate signed lower polynomials by gap. F is the inverse
        # of B_st=(-1)^gap(1+...+x^gap).
        i=ranks[t];v=[0]*(i+1)
        if i==0:v=[1]
        else:
            acc={}
            for s,b in F.items():
                if s&t!=s:continue
                gap=i-ranks[s]
                A=acc.setdefault(gap,[0]*len(b))
                for j,u in enumerate(b):A[j]+=u
            for gap,A in acc.items():
                sign=(-1)**(gap+1)
                for j,u in enumerate(A):
                    for z in range(j,j+gap+1):v[z]+=sign*u
        F[t]=v;sign=(-1)**(r-i)
        for j,u in enumerate(v):h[r-i+j]+=sign*u
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    g=[]
    for i in range((r-1)//2+1):
        g.append(h[i])
        for j in range(r-2*i):h[i+j]-=g[-1]*comb(r-1-2*i,j)
    assert not any(h) and min(g)>0
    if len(g)==3:
        a,b,c=g;return b*b-4*a*c
    if len(g)==4:
        a,b,c,d=g;return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d
    raise AssertionError
n=8;results={}
for d in range(4):
    cnt=0;mn=None
    for k in range(d,n+1):
        if (d==0 and k>0) or (d==1 and k!=1):continue
        for ls in geo[k] if d==3 else [()]:
            if d==3 and (1<<k)-1 in ls:continue
            for loops in range(n-k+1):
                for m in comps(n-loops,k):
                    val=cert(m,loops,ls,d);cnt+=1
                    if mn is None or val<mn[0]:mn=(val,k,m,loops,ls)
                    if val<=0:print("suspect",d,mn,flush=True);raise SystemExit
    results[d]=cnt,mn;print("dual rank",d,results[d],flush=True)
```

