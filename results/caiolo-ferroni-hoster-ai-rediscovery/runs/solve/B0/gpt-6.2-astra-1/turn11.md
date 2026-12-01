```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb
import networkx as nx

def simple3(kmax):
    levels = [[()]]
    for k in range(kmax):
        buckets = defaultdict(list)
        for L in levels[-1]:
            lines = list(L) + [2**a+2**b for a,b in combinations(range(k),2)
                               if not any((u>>a)&(u>>b)&1 for u in L)]
            def extend(i, used, chosen):
                if i < len(lines):
                    yield from extend(i+1,used,chosen)
                    s=lines[i]
                    if not s&used:
                        yield from extend(i+1,used|s,chosen+(s,))
                else:
                    yield tuple(sorted([s for s in L if s not in chosen] +
                                       [s+(1<<k) for s in chosen]))
            for H in extend(0,0,()):
                G=nx.Graph()
                G.add_nodes_from((i,{'c':'p'}) for i in range(k+1))
                for j,u in enumerate(H,k+1):
                    G.add_node(j,c='l')
                    G.add_edges_from((i,j) for i in range(k+1) if u>>i&1)
                key=tuple(sorted(tuple(sorted(G.degree(v) for v in G[i])) for i in range(k+1)))
                bucket=buckets[key]
                if not any(nx.is_isomorphic(G,F,node_match=lambda a,b:a['c']==b['c'])
                           for _,F in bucket):
                    bucket.append((H,G))
        levels.append([H for bucket in buckets.values() for H,G in bucket])
    return levels

@lru_cache(None)
def compositions(total,k):
    if k==0:return [()] if not total else []
    return [(v,)+rest for v in range(1,total-k+2)
            for rest in compositions(total-v,k-1)]

def dualh(n,d,L,mults):
    E=(1<<n)-1
    cm=[];pos=0
    for m in mults:
        cm.append(((1<<m)-1)<<pos)
        pos+=m
    def rkN(s):
        z=sum(1<<j for j,c in enumerate(cm) if c&s)
        v=z.bit_count()
        if d<3 or v<=2:return min(d,v)
        return 2 if any((u&z)==z for u in L) else 3
    R=[s.bit_count()+rkN(E^s)-d for s in range(E+1)]
    flats=[s for s in range(E+1) if all(R[s|1<<j]>R[s] for j in range(n) if not s>>j&1)]
    F={}
    for s in flats:
        r=R[s]
        if not r:F[s]=[1];continue
        f=[0]*(r+1);h=[0]*r
        for t,p in F.items():
            if t&s!=t:continue
            u=r-R[t];sign=1 if u%2 else -1
            for i,z in enumerate(p):
                for a in range(i,i+u):
                    f[a]+=sign*z;h[a]+=sign*z
                f[i+u]+=sign*z
        F[s]=f
    return tuple(h)

def exact(h):
    p=list(h);l=len(p)-1;g=[]
    for i in range(l//2+1):
        a=p[i];g.append(a)
        for j in range(l-2*i+1):p[i+j]-=a*comb(l-2*i,j)
    assert not any(p) and min(g)>0
    if len(g)==3:
        a,b,c=g;return b*b-4*a*c
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d
n=8;levels=simple3(n)
print('line systems',list(map(len,levels)),flush=True)
for d in range(4):
    hist=Counter()
    for k in range(d,n+1):
        if d<=1 and k!=d:continue
        types=levels[k] if d==3 else [()]
        for L in types:
            if d==3 and ((1<<k)-1) in L:continue
            for total in range(k,n+1):
                for mults in compositions(total,k):
                    hist[dualh(n,d,L,mults)]+=1
    cert={h:exact(h) for h in hist}
    print('rank',n-d,'cases',hist.total(),'distinct H',len(hist),'min discr',min(cert.values()),flush=True)
    if min(cert.values())<0:print("failure",min(cert,key=cert.get));break
```
