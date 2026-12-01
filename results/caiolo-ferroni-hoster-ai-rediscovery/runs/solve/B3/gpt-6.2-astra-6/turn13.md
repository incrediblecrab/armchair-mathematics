```python
from collections import defaultdict, Counter
from itertools import combinations
from functools import lru_cache
import networkx as nx

# All simple matroids of rank at most 3 on k points, stored by lines of size >=3.
def extensions(k, L):
    used = {p for line in L for p in combinations(line, 2)}
    lines = list(L) + [p for p in combinations(range(k), 2) if p not in used]
    def rec(j, taken, chosen):
        yield tuple(sorted([s for s in L if s not in chosen] +
                           [s+(k,) for s in chosen]))
        for i in range(j, len(lines)):
            s = lines[i]
            if taken.isdisjoint(s):
                yield from rec(i+1, taken.union(s), chosen+(s,))
    yield from rec(0, set(), ())

def graph(k, L):
    G = nx.Graph()
    G.add_nodes_from(range(k), kind="point")
    for j,s in enumerate(L, k):
        G.add_node(j, kind="line")
        G.add_edges_from((i,j) for i in s)
    return G

def key(k,L):
    return (tuple(sorted(map(len,L))),
            tuple(sorted(tuple(sorted(len(s) for s in L if i in s))
                         for i in range(k))))

N=8
full=(1<<N)-1
sizes=[s.bit_count() for s in range(full+1)]
def profiles(k,n):
    if not k:
        yield ()
    else:
        for i in range(1,n-k+2):
            for rest in profiles(k-1,n-i):
                yield (i,)+rest

def check(k,L,counts):
    lines=[sum(1<<i for i in s) for s in L]
    sr=[s.bit_count() if s.bit_count()<=2 else
        (2 if any(s&b==s for b in lines) else 3) for s in range(1<<k)]
    cols=[1<<i for i in range(k) for _ in range(counts[i])]
    cols += [0]*(N-len(cols))
    img=[0]*(full+1)
    for s in range(1,full+1):
        bit=s&-s
        img[s]=img[s^bit]|cols[bit.bit_length()-1]
    corank=sr[-1]; r=N-corank
    rk=[sizes[s]-corank+sr[img[full^s]] for s in range(full+1)]
    flats=[s for s in range(full+1)
           if all(s>>i&1 or rk[s|1<<i]>rk[s] for i in range(N))]
    # A[s] counts rank-selected chains ending at the proper flat s, including s.
    A={}
    flags=[0]*(1<<(r-1))
    flags[0]=1
    for s in flats:
        j=rk[s]
        if not 0<j<r:continue
        row=[0]*(1<<(j-1)); row[0]=1
        for t,(off,prev) in A.items():
            if t&s==t:
                for i,v in enumerate(prev):row[off+i]+=v
        off=1<<(j-1)
        A[s]=(off,row)
        for i,v in enumerate(row):flags[off+i]+=v
    for i in range(r-1):
        for s in range(len(flags)):
            if s>>i&1:flags[s]-=flags[s^(1<<i)]
    h=[0]*((r+1)//2)
    for s in range(1<<(r-2)):
        if not s&(s>>1):h[s.bit_count()]+=flags[-1-s]
    assert min(h)>0
    if len(h)==3:
        a,b,c=h; disc=b*b-4*a*c
    elif len(h)==4:
        a,b,c,d=h
        disc=b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    else: raise AssertionError
    return r,h,disc

geoms=[()]
tested=Counter()
mins={}
for k in range(N+1):
    for L in geoms:
        for cnt in profiles(k,N):
            r,h,disc=check(k,L,cnt)
            tested[r]+=1
            if r not in mins or disc<mins[r]:mins[r]=disc
            if disc<0:
                print("failure",k,L,cnt,r,h,disc);quit()
    print("simplification size",k,"incidence types",len(geoms),flush=True)
    if k==N:break
    bykey=defaultdict(list); new=[]; seen=set()
    for L in geoms:
        for M in extensions(k,L):
            if M in seen:continue
            seen.add(M);G=graph(k+1,M);bucket=bykey[key(k+1,M)]
            if any(nx.is_isomorphic(G,F,node_match=lambda a,b:a["kind"]==b["kind"])
                   for F in bucket):continue
            new.append(M);bucket.append(G)
    geoms=new
print("checked presentations by rank",dict(sorted(tested.items())))
print("minimum gamma discriminants",dict(sorted(mins.items())))
```
