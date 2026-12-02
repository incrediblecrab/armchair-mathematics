```python
from functools import cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np

n=14
def edge(a,b):
    return tuple(sorted((a,b)))
def shift(p,r):
    a,b=p
    return edge((a+2*r)%n,(b+2*r)%n)
def cross(p,q):
    a,b=p; c,d=q
    return a<c<b<d or c<a<d<b
def bits(A):
    while A:
        z=A&-A
        yield z.bit_length()-1
        A-=z
D=[]; groups=[]
for p in combinations(range(n),2):
    if 1<p[1]-p[0]<n-1 and p not in D:
        groups.append(tuple(range(len(D),len(D)+7)))
        D.extend(shift(p,j) for j in range(7))
bit={p:1<<i for i,p in enumerate(D)}
allch=(1<<len(D))-1
lo={r:sum(((1<<(7-r))-1)<<g[0] for g in groups) for r in range(1,7)}
def rot(P,r):
    return ((P&lo[r])<<r)|((P&(allch^lo[r]))>>(7-r)) if r else P
def canon(P):
    return min(rot(P,r) for r in range(7))
def unpack(P):
    return sorted(D[i] for i in bits(P))
conf=[sum(1<<j for j,q in enumerate(D) if cross(p,q)) for p in D]
seeds=set()
def save(P):
    if all(P&rot(P,r) for r in (1,2,3)):
        seeds.add(canon(P))
for group in groups:
    for abc in combinations(group,3):
        A=sum(1<<i for i in abc)
        if canon(A)!=A or any(conf[i]&A for i in abc):
            continue
        extras=list(bits(allch & ~(A|conf[abc[0]]|conf[abc[1]]|conf[abc[2]])))
        save(A)
        for i in extras:
            save(A|(1<<i))
        for i,j in combinations(extras,2):
            if not conf[i]&(1<<j):
                save(A|(1<<i)|(1<<j))
ps=sorted(seeds)
assert len(ps)==2500
@cache
def triang(a,b):
    if b-a<=2:
        return (0,)
    return tuple(s|t|bit.get((a,j),0)|bit.get((j,b),0)
                 for j in range(a+1,b) for s in triang(a,j) for t in triang(j,b))
T=triang(0,n-1)
def columns(T):
    out=[]
    for off in range(0,len(D),64):
        w=np.fromiter(((t>>off)&((1<<64)-1) for t in T),dtype=np.uint64,count=len(T))
        for j in range(min(64,len(D)-off)):
            out.append(int.from_bytes(np.packbits((w&np.uint64(1<<j))!=0,bitorder="little").tobytes(),"little"))
    return out
S=[t for t in T if t&bit[0,2]]
X=[t for t in T if not t&bit[0,2]]
sx=columns(S); xx=columns(X)
sf=(1<<len(S))-1; xf=(1<<len(X))-1
ext=[]; loss=[]; env=[]
for A in ps:
    u=0; v=0; e=xf
    for r in range(7):
        a=xf; b=c=0
        for i in bits(rot(A,r)):
            a &= xx[i]
            b |= sx[i]
            c |= xx[i]
        u |= a
        v |= sf^b
        e &= c
    assert u and not (u & ~e)
    ext.append(u); loss.append(v); env.append(e)
yc=[v.bit_count() for v in loss]
best=max((ext[i].bit_count()-yc[i],i) for i in range(len(ps)))
threshold,champ=best
print("best single orbit:",threshold,unpack(ps[champ]),flush=True)
inc=[sum(1<<j for j,A in enumerate(ps) if A&(1<<i)) for i in range(len(D))]
adj=[]
for j,A in enumerate(ps):
    v=((1<<len(ps))-1)^(1<<j)
    for r in range(7):
        h=0
        for i in bits(rot(A,r)):
            h |= inc[i]
        v &= h
    adj.append(v)
print("compatibility edges:",sum(t.bit_count() for t in adj)//2,flush=True)

def peel(bound):
    active=sum(1<<i for i in range(len(ps)) if env[i].bit_count()-yc[i]>bound)
    adj2=[v&active for v in adj]
    counts=[active.bit_count()]
    while active:
        ub={}
        dead=0
        for i in bits(active):
            u=ext[i]
            for j in bits(adj2[i]):
                u |= ext[j]
            ub[i]=u.bit_count()
            if ub[i]-yc[i]<=bound:
                dead |= 1<<i
        active &= ~dead
        for i in bits(active):
            adj2[i] &= active
        cut=0
        for i in bits(active):
            for j in bits(adj2[i] & ((1<<i)-1)):
                y=(loss[i]|loss[j]).bit_count()
                if min(ub[i],ub[j])-y<=bound or (env[i]&env[j]).bit_count()-y<=bound:
                    adj2[i] ^= 1<<j
                    adj2[j] ^= 1<<i
                    cut+=1
        counts.append(active.bit_count())
        if not (dead or cut):
            break
    print("gain threshold, remaining vertices by round, residual edges:",
          bound,counts,sum(adj2[i].bit_count() for i in bits(active))//2,flush=True)
    return active,adj2

active,nb=peel(threshold)
if active:
    start=monotonic()
    nodes=0
    winner=(threshold,ext[champ].bit_count(),yc[champ],(champ,))
    class Cap(Exception): pass
    def dfs(cand,u,v,path):
        global winner,nodes
        nodes+=1
        if nodes%1024==0 and monotonic()-start>85:
            raise Cap
        gain=u.bit_count()-v.bit_count()
        if path and gain>winner[0]:
            winner=(gain,u.bit_count(),v.bit_count(),path)
            print("improved:",winner[:3],[unpack(ps[i]) for i in path],flush=True)
        if not cand:
            return
        y=v.bit_count()
        pool=u
        for i in bits(cand):
            pool |= ext[i]
        if pool.bit_count()-y<=winner[0]:
            return
        while cand:
            z=cand&-cand; cand-=z; i=z.bit_length()-1
            v1=v|loss[i]
            if pool.bit_count()-v1.bit_count()>winner[0]:
                dfs(cand&nb[i],u|ext[i],v1,path+(i,))
    try:
        dfs(active,0,0,())
        exact=True
    except Cap:
        exact=False
    print("n=14 compatible unions exact maximum established, nodes, gain,x,y,seeds:",
          exact,nodes,*winner[:3],[unpack(ps[i]) for i in winner[3]],flush=True)
    if not exact and winner[0]<0:
        peel(0)
else:
    print("n=14 exact maximum nonempty compatible-union gain,x,y,seed:",
          threshold,ext[champ].bit_count(),yc[champ],unpack(ps[champ]))
```
