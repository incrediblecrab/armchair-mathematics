```python
import itertools as it
import math, time
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(a,b): return ix[tuple(sorted((a,b)))]
A=np.array([[edge(f[a],f[b]) for a,b in E] for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
choose=np.array([[math.comb(i,j) if i>=j else 0 for i in range(30)] for j in range(9)])
def indices(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
def reps(k):
    # Increasing fixed-popcount masks are in colexicographic order.
    size=math.comb(30,k); seen=bytearray(size); mask=(1<<k)-1
    j=np.arange(1,k+1)
    for rank in range(size):
        if not seen[rank]:
            ids=tuple(indices(mask))
            images=np.sort(A[:,ids],axis=1)
            ranks=np.unique(choose[j,images].sum(axis=1))
            assert ranks[0]==rank
            for z in ranks: seen[z]=1
            yield mask,ids,len(ranks)
        x=mask&-mask; y=mask+x
        mask=y+(((y^mask)//x)>>2)

def holes(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b: yield tuple(edge(i,j) for i,j in zip(path,path[1:]+path[:1]))
        return
    for z in G[b]:
        if z>a and z not in path and all(z not in G[h] for h in path[1:-1]):
            yield from holes(path+[z])
C=[tuple(sorted(c)) for a in G for c in holes([a])]
assert Counter(map(len,C))=={3:20,5:12,6:40}
@lru_cache(None)
def original(k,r):
    if k+2*r>7: return None
    t=np.ones((3,)*r,dtype=np.int64)
    for ps in it.product(range(3),repeat=r):
        val=[99,99]; val[k%2]=k
        for p in ps:
            h,j=val; a,b=2*p+2,7-2*p
            val=[min(h+a,j+b),min(j+a,h+b)]
        t[ps]=val[1]>=9
    return None if t.all() else t
look=[]
for c in C:
    d={}
    for r in range(len(c)+1):
        for unit in it.combinations(c,r):
            sc=tuple(i for i in c if i not in unit)
            t=original(r,len(sc))
            if t is not None: d[sum(1<<i for i in unit)]=(sc,t)
    look.append((sum(1<<i for i in c),d))
def base(U):
    f={}
    for c,d in look:
        z=d.get(c&U)
        if z is not None:
            sc,t=z
            f[sc]=f[sc]&t if sc in f else t
    return f

# The only positive best-class arc costs that can participate in a
# violation are 2 and 4. Contract cost-zero unit arcs with parity switch.
single=[np.array([1,0,0]),np.array([0,0,1])]
pair=[np.ones((3,3),dtype=np.int64) for _ in range(2)]
for a,b in it.product((0,2),repeat=2):
    pair[int(a==b)][a,b]=0
def add_best(f,U,ids):
    adj=[[] for _ in range(12)]
    for i in ids:
        a,b=E[i]; adj[a].append(b); adj[b].append(a)
    parity=[-1]*12; comp=[-1]*12
    for root in range(12):
        if parity[root]!=-1: continue
        parity[root]=0; comp[root]=root; stack=[root]
        while stack:
            a=stack.pop()
            for b in adj[a]:
                if parity[b]<0:
                    parity[b]=1-parity[a]; comp[b]=root; stack.append(b)
                elif parity[b]==parity[a]: return {():np.array(0)}
    groups={}
    f=dict(f)
    for i,(a,b) in enumerate(E):
        if U>>i&1: continue
        c,d=comp[a],comp[b]; sig=parity[a]^parity[b]
        if c==d:
            sc=(i,); t=single[sig]
            f[sc]=f[sc]&t if sc in f else t
        else:
            group=groups.setdefault((min(c,d),max(c,d)),[])
            for j,s in group:
                sc=(j,i); t=pair[s^sig]
                f[sc]=f[sc]&t if sc in f else t
            group.append((i,sig))
    return f

def count(U,F):
    if () in F and not F[()]: return 0
    var=set(indices(((1<<30)-1)^U))
    dom={v:3 for v in var}
    restricted={}
    for sc,t in F.items():
        if len(sc)==1:
            v=sc[0]; ids=np.flatnonzero(t)
            if not len(ids): return 0
            dom[v]=len(ids); restricted[v]=ids
    fac=[]
    for sc,t in F.items():
        if len(sc)<2: continue
        for axis,v in enumerate(sc):
            if v in restricted: t=t.take(restricted[v],axis=axis)
        if not t.any(): return 0
        if not t.all(): fac.append((sc,t))
    scalar=1
    while var:
        hood={v:set() for v in var}
        for sc,t in fac:
            for v in sc: hood[v].update(sc)
        v=min(var,key=lambda i:(math.prod(dom[j] for j in hood[i]),len(hood[i]),i))
        var.remove(v)
        bag=sorted(hood[v])
        if not bag:
            scalar*=dom[v]; continue
        val=1; nf=[]
        for sc,t in fac:
            if v in sc: val=val*t.reshape(tuple(dom[j] if j in sc else 1 for j in bag))
            else: nf.append((sc,t))
        out=val.sum(axis=bag.index(v),dtype=np.int64)
        if not out.any(): return 0
        bag.remove(v)
        if bag: nf.append((tuple(bag),out))
        else: scalar*=int(out)
        fac=nf
    return scalar

for k in (5,6,7,8):
    stats=Counter(); types=Counter(); highest=(0,1,())
    done=True
    for U,ids,n in reps(k):
        if time.monotonic()-start>258:
            done=False; break
        f=base(U); a=count(U,f); b=count(U,add_best(f,U,ids)) if a else 0
        assert 0<=b<=a<=3**(30-k)
        stats["orbits"]+=1; stats["skeletons"]+=n
        stats["eligible"]+=n*a; stats["six-cut feasible"]+=n*b
        stats["every four-class partition fails"]+=n*(a-b)
        label="ineligible" if not a else "mixed" if 0<b<a else "all feasible" if b else "all fail"
        types[label,"orbits"]+=1; types[label,"labeled"]+=n
        if a and (a-b)*highest[1]>a*highest[0]: highest=(a-b,a,ids)
        if k==8 and stats["orbits"]%10000==0:
            print("eight-unit progress",stats["orbits"],round(time.monotonic()-start,1),flush=True)
    if done: assert stats["skeletons"]==math.comb(30,k)
    if k==5:
        assert (stats["eligible"],stats["six-cut feasible"])==(127071151917738,105259051181988)
    print("units",k,"complete",done,dict(stats),dict(types),"largest failing fraction",highest,
          "seconds",round(time.monotonic()-start,2),flush=True)
    if not done: break
```
