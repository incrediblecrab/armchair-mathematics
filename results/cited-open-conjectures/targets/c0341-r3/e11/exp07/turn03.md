```python
import itertools as it
from collections import Counter
import numpy as np

# Standalone: no files or interpreter state from earlier runs are needed.
P = range(1,5)
M = [x for x in range(128) if x.bit_count()==3]
E = list(it.combinations(range(4),2))
def good(x,y,z):
    return x+y+z<=9 and 2*max(x,y,z)<=x+y+z
def labels(x,y):
    r=(x&y).bit_count()
    return tuple(p for p in P if max(0,3-p)<=r<=4-p)
def orb(A):
    return tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(A)) for j in range(7)))
def idx(t):
    return sum((p-1)<<(2*i) for i,p in enumerate(t))
def bits(n):
    while n:
        x=n&-n
        yield x.bit_length()-1
        n-=x

# Four boundary terminals ordered (top-left,bottom-left,top-right,bottom-right).
# A pair of prism triangles is one column; its shared spoke sees all four.
D={}
for y in [56,25,11,7]:
    for z,w in it.product(M,repeat=2):
        A=(7,y,z,w)
        D.setdefault(orb(A),A)
A=list(D.values())
L={(x,y):labels(x,y) for x in M for y in M}
T=list(it.product(P,repeat=4))
T.sort(key=idx)
assert len(T)==256 and all(idx(t)==j for j,t in enumerate(T))
ext=[]
by_metric={}
for h,a in enumerate(A):
    mask=0
    for s in M:
        for t in it.product(*(L[x,s] for x in a)):
            mask |= 1<<idx(t)
    ext.append(mask)
    for q in it.product(*(L[a[i],a[j]] for i,j in E)):
        by_metric[q]=by_metric.get(q,0)|(1<<h)

triangles=[[E.index(e) for e in it.combinations(v,2)] for v in it.combinations(range(4),3)]
legal={}
U={}
pair_bad=fixed_ok=fixed_total=0
worst=None
for q in it.product(P,repeat=6):
    if not all(good(*(q[e] for e in tr)) for tr in triangles): continue
    ts=[j for j,t in enumerate(T) if all(good(x,t[i],t[k]) for x,(i,k) in zip(q,E))]
    m=sum(1<<j for j in ts)
    base=by_metric.get(q,0)
    legal[q]=m
    U[q]=sum(1<<h for h in bits(base) if not m&~ext[h])
    fixed=[j for j in ts if q[1]==1 and T[j][0]==T[j][2]==4]
    fixed_total+=len(fixed)
    for j in fixed:
        fixed_ok+=any((ext[h]>>j)&1 for h in bits(base))
    # For two independently prescribed spokes on opposite sides of this
    # separator, can a single boundary coloring extend to both?
    if not U[q]:
        for j in ts:
            reachable=0
            for h in bits(base):
                if (ext[h]>>j)&1: reachable|=ext[h]
            excluded=(m&~reachable).bit_count()
            pair_bad+=excluded
            if excluded and worst is None: worst=(q,T[j],T[next(bits(m&~reachable))])
print("K4 boundary orbits",len(A),"eligible complete boundary metrics",len(legal),
      "metric/spoke choices",sum(m.bit_count() for m in legal.values()),flush=True)
print("universal orbit count histogram",sorted(Counter(x.bit_count() for x in U.values()).items()))
print("fixed-column choices colorable",fixed_ok,"of",fixed_total,
      "ordered incompatible two-spoke choices",pair_bad,"example",worst,flush=True)

# Global certificate for a Cartesian product of profiles on the actual
# five-column core. Fix one ordered pair of rim triples in each of the
# five gaps. On each column choose a completed metric for which these
# rim triples extend for EVERY legal spoke prescription. Then the five
# spokes vary independently. Use a max-product walk to maximize the
# size of this certified family within a small explicit palette.
pool=[7,56,25,11,88,73,82]
states=list(it.product(pool,repeat=2))
oi={k:j for j,k in enumerate(D)}
options=[[] for _ in A]
for q,hm in U.items():
    for h in bits(hm):
        options[h].append((q,legal[q]))
cache={}
def choice(h,fixed):
    key=h,fixed
    if key in cache:return cache[key]
    best=(0,(),0)
    for q,m in options[h]:
        if fixed:
            if q[1]!=1:continue
            m &= sum(1<<j for j,t in enumerate(T) if t[0]==t[2]==4)
        if m.bit_count()>best[0]: best=m.bit_count(),q,m
    cache[key]=best
    return best
H=[[oi[orb(s+t)] for t in states] for s in states]
edges=[[(i,j,choice(h,f)[0]) for i,row in enumerate(H) for j,h in enumerate(row)
        if choice(h,f)[0]] for f in (False,True)]
ans=(0,None)
for k in range(len(states)):
    dp={k:(1,(k,))}
    for step in range(5):
        nd={}
        for i,j,n in edges[step==0]:
            if i not in dp: continue
            v,path=dp[i]
            if j not in nd or v*n>nd[j][0]:nd[j]=v*n,path+(j,)
        dp=nd
    if k in dp and dp[k][0]>ans[0]:ans=dp[k]
size,path=ans
print("fixed-triangle full-core certified product size",size)
if path:
    print("rim pairs at five gaps", [states[j] for j in path[:-1]])
    for i,(v,w) in enumerate(zip(path,path[1:])):
        n,q,m=choice(H[v][w],i==0)
        print("column",i,"completed metric",q,"spoke choices",n,
              "first choice",T[next(bits(m))])
    # Product certifies target colorability, not automatically odd girth:
    # separately count an explicitly odd-girth-eligible subfamily below.
    # Restrict to spoke choices whose entire column maps by label-preserving
    # terminal map to one eligible complete metric on the distinct rim triples
    # and independently attached spokes. Instead, directly exhibit and check
    # a deterministic sample of full profiles via exact parity distances.
    import random, networkx as nx
    rng=random.Random(741)
    dist=Counter()
    for trial in range(128):
        G=nx.Graph()
        n=15
        ps=[0]*30
        for i,(v,w) in enumerate(zip(path,path[1:])):
            _,q,m=choice(H[v][w],i==0)
            t=T[rng.choice(list(bits(m)))]
            for j in range(2):
                back,forward,spoke=5*j+(i-1)%5,5*j+i,10+i
                vals=(t[j],t[j+2],q[1 if j==0 else 4])
                ps[15*j+3*i:15*j+3*i+3]=vals
                for (u,y),p in zip(((back,spoke),(spoke,forward),(back,forward)),vals):
                    for d in (2*p,9-2*p):
                        nx.add_path(G,[u,*range(n,n+d-1),y]); n+=d-1
        # The shortest odd closed walk can be based at a terminal since
        # every cycle contains one. Any single paired edge gives length 9.
        par=nx.Graph()
        for x,y in G.edges:
            for a in range(2): par.add_edge((x,a),(y,1-a))
        og=min(nx.shortest_path_length(par,(v,0),(v,1)) for v in range(15))
        dist[og]+=1
        if trial==0:
            print("sample p",''.join(map(str,ps)),"n,m,planar,oddg",
                  len(G),len(G.edges),nx.check_planarity(G)[0],og)
    print("exact odd-girth counts in 128 sampled product profiles",sorted(dist.items()))
```
