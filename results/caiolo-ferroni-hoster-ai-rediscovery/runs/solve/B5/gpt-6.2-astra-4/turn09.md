```python
from itertools import combinations
from functools import lru_cache
from collections import Counter,defaultdict
from math import comb
import networkx as nx, time
start=time.time()
def simple3(n,prev):
    # All simple point-line systems, including the all-collinear system.
    groups=defaultdict(list); out=[]
    for lines in prev:
        pairs=set(combinations(range(n-1),2))
        for L in lines: pairs.difference_update(combinations(L,2))
        old=list(lines)+list(sorted(pairs))
        def add(i,taken,sel):
            S=tuple(sorted([L for L in lines if L not in sel]+[L+(n-1,) for L in sel]))
            g=nx.Graph()
            g.add_nodes_from(range(n),color='p')
            for j,L in enumerate(S):
                g.add_node(n+j,color='l')
                g.add_edges_from((u,n+j) for u in L)
            key=nx.weisfeiler_lehman_graph_hash(g,node_attr='color')
            if not any(nx.is_isomorphic(g,h,node_match=lambda a,b:a==b) for h in groups[key]):
                groups[key].append(g);out.append(S)
            for j in range(i,len(old)):
                L=old[j]
                if taken.isdisjoint(L): add(j+1,taken.union(L),sel+(L,))
        add(0,set(),())
    return out
S=[(),(),[()]]
for m in range(3,9): S.append(simple3(m,S[-1]))
print("simple systems, all-collinear included",list(map(len,S[2:])),round(time.time()-start,1),flush=True)
def comps(n,m):
    if m==0:
        if n==0:yield ()
    else:
        for i in range(1,n-m+2):
            for v in comps(n-i,m-1):yield (i,)+v
def hf(rho):
    N=len(rho);r=rho[-1]
    flats=[a for a in range(N) if all(rho[a|(1<<i)]!=rho[a] for i in range(N.bit_length()-1) if not a>>i&1)]
    f={}
    for b in flats:
        k=rho[b]
        if k==0:f[b]=(1,);continue
        row=[0]*(k+1);h=row.copy()
        for a,v in f.items():
            if a&b!=a:continue
            d=k-rho[a];s=(-1)**(d-1)
            for i,g in enumerate(v):
                h[i]-=s*g
                for j in range(d+1):row[i+j]+=s*g
        f[b]=tuple(row)
    H=tuple(x+y for x,y in zip(h,row))[1:]
    assert H==H[::-1]
    return H
def test(n,c,parts,lines):
    m=len(parts);N=1<<n
    # Mask of the simplification represented in a subset of the dual.
    typ=[]
    for j,d in enumerate(parts):typ.extend([1<<j]*d)
    typ.extend([0]*(n-len(typ)))
    A=[0]*N
    for i in range(1,N):
        v=i&-i;A[i]=A[i-v]|typ[v.bit_length()-1]
    lines=[sum(1<<j for j in L) for L in lines]
    rank=[min(c,v.bit_count()) for v in range(1<<m)]
    if c==3:
        for L in lines:
            v=L
            while v:
                rank[v]=min(rank[v],2);v=(v-1)&L
    rho=[v.bit_count()+rank[A[-1-v]]-c for v in range(N)]
    H=hf(rho);d=len(H)-1
    g=[]
    for i in range(d//2+1):g.append(H[i]-sum(comb(d-2*j,i-j)*z for j,z in enumerate(g)))
    assert min(g)>0
    if len(g)==3:assert g[1]**2>=4*g[0]*g[2],(parts,lines,H)
    if len(g)==4:
        a,b,c1,e=g
        assert b*b*c1*c1-4*a*c1**3-4*b**3*e-27*a*a*e*e+18*a*b*c1*e>=0
    return H
counts=Counter(); polys=defaultdict(set)
for n in range(5,9):
    for c in range(n-4):
        for m in range(c,n+1):
            if c==0 and m or c==1 and m!=1:continue
            systems=S[m] if c==3 else [()]
            for L in systems:
                if c==3 and any(len(l)==m for l in L):continue
                for nonloops in range(m,n+1) if m else [0]:
                    for parts in comps(nonloops,m):
                        if c<=2 and parts!=tuple(sorted(parts)):continue
                        H=test(n,c,parts,L)
                        counts[n,c]+=1;polys[n,c].add(H)
print("n, dual rank, cases before deduplicating multiplicities, distinct H:")
for k in sorted(counts):print(k,counts[k],len(polys[k]))
print("elapsed",round(time.time()-start,1))
```

