```python
import itertools as it
import time
from collections import Counter
from functools import cache
import networkx as nx
import numpy as np

# Strengthen the two-block gluing test: can one extend EVERY heptagon
# precoloring at a common circular ratio p/q strictly below 5/2?
# This tests the upper bound on the glued object, not just its chosen weights.
start = time.monotonic()
def edge(u,v):
    return min(u,v),max(u,v)

def cycles(g,n):
    def dfs(p):
        if len(p)==n:
            if p[1]<p[-1] and p[0] in g[p[-1]]:
                yield p
        else:
            for v in g[p[-1]]:
                if v>p[0] and v not in p:
                    yield from dfs(p+(v,))
    return sorted(f for u in g for f in dfs((u,)))

blocks=[]
g=nx.cycle_graph(5)
known=((0,13),(2,16),(3,4),(5,6),(8,9))
for t,a in enumerate((0,2,5,8),1):
    x,y=g[a]
    n=len(g)
    g.remove_node(a)
    nx.add_path(g,(a,n,n+1,n+2))
    g.add_edges_from(it.product((x,y),(a,n+2)))
    ps=[{edge(v,f[i-1]) for i,v in enumerate(f)} for f in cycles(g,5)]
    H=set()
    def hit(s):
        p=next((p for p in ps if p.isdisjoint(s)),None)
        if p is None:
            assert len(s)==t+1
            H.add(tuple(sorted(s)))
        elif len(s)<=t:
            for e in p:
                hit(s|{e})
    hit(set())
    for F in sorted(H,key=lambda f:(f!=known,f)):
        h=g.copy()
        for u,v in F:
            n=len(h)
            h.remove_edge(u,v)
            nx.add_path(h,(u,n,n+1,v))
        if any(t==b[0] and nx.is_isomorphic(h,b[2]) for b in blocks):
            continue
        planar,emb=nx.check_planarity(h)
        assert planar
        faces=[]
        half={}
        for u in h:
            for v in h[u]:
                if (u,v) not in half:
                    f=emb.traverse_face(u,v)
                    assert len(f)==len(set(f))==7
                    half.update({(x,f[(i+1)%7]):len(faces) for i,x in enumerate(f)})
                    faces.append(f)
        assert len(faces)==2*t+2
        blocks.append((t,F,h,half,len(faces),cycles(h,7)))

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

@cache
def words(T):
    # For p=5T+7, q=2T+3, an oriented edge increment is q+x,
    # 0<=x<=T+1. A C7 winds 3 or 4 times; reverse all colors to
    # normalize to winding 3. Then exactly sum(x_i)=T.
    return np.array([tuple(b-a-1 for a,b in zip((-1,)+w,w+(T+6,)))
                     for w in it.combinations(range(T+6),6)],dtype=np.int16)

@cache
def wordcut(T,plus,minus,bound):
    v=words(T)
    sums=np.zeros(len(v),np.int16)
    for i in bits(plus):
        sums+=v[:,i]
    for i in bits(minus):
        sums-=v[:,i]
    return int.from_bytes(np.packbits(sums<=bound,bitorder="little").tobytes(),"little")

def extend(b,T):
    t,F,g,half,n,rims=b
    p,q,r=5*T+7,2*T+3,T+1
    assert 3*p-7*q==T and 4*p-7*q==T+p
    subs=list(range(1,2**n-1))
    internal=np.array([sum(bool(s>>half[u,v]&s>>half[v,u]&1) for u,v in g.edges)
                       for s in subs],dtype=np.int16)
    size=np.array([s.bit_count() for s in subs],dtype=np.int16)
    # An unpinned edge splits r units integrally between its two dual faces.
    # Face demands are T or T+p; exactly half the faces have the latter.
    # Feasibility is equivalent to D(S)>=r*|E(S)| for all dual subsets:
    # these are the integral flow cuts of the edge-supply allocation.
    base=[]
    for H in it.combinations(range(n),n//2):
        hs=sum(1<<j for j in H)
        d=T*size+p*np.array([(hs&s).bit_count() for s in subs],dtype=np.int16)-r*internal
        if d.min()>=0:
            base.append(d)
    full=(1<<len(words(T)))-1
    hist=Counter()
    first=None
    for f in rims:
        pr=[(half[v,f[(i+1)%7]],half[f[(i+1)%7],v]) for i,v in enumerate(f)]
        plus=[sum((1<<j) for j,(u,v) in enumerate(pr) if (s>>u&1) and not (s>>v&1))
              for s in subs]
        minus=[sum((1<<j) for j,(u,v) in enumerate(pr) if (s>>v&1) and not (s>>u&1))
               for s in subs]
        # Pin the seven transfers. The modified cut subtracts the fixed
        # crossing inflow, x_j or r-x_j depending on its orientation.
        groups={}
        for i,k in enumerate(zip(plus,minus)):
            if k!=(0,0):
                groups.setdefault(k,[]).append(i)
        groups=[(u,v,np.array(ii),r*v.bit_count()) for (u,v),ii in groups.items()]
        ok=0
        for slack in base:
            part=full
            for u,v,ii,off in groups:
                rhs=int(slack[ii].min())-off
                if rhs < (-T if v else 0):
                    part=0
                    break
                if rhs < (T if u else 0):
                    part &= wordcut(T,u,v,rhs)
                    if not part:
                        break
            ok |= part
            if ok==full:
                break
        hist[ok.bit_count()]+=1
        if ok!=full and first is None:
            j=next(bits(full^ok))
            first=(f,tuple(map(int,words(T)[j])))
    return len(base),hist,first

# Cross-check the flow criterion on the explicit 27-vertex block using an
# independent vertex-color encoding on both an accepted and a rejected word
# whenever available. Circular colors encode consecutive q-subsets of [p].
def direct(g,f,word,T):
    from pysat.solvers import Solver
    p,q=5*T+7,2*T+3
    cs=[]
    def X(v,c):
        return 1+p*v+c
    for v in g:
        cs.append([X(v,c) for c in range(p)])
    for u,v in g.edges:
        for i in range(p):
            cs.append([-X(u,i)]+[X(v,(i+d)%p) for d in range(q,p-q+1)])
            cs.extend([-X(u,i),-X(v,(i+d)%p)] for d in range(p) if not q<=d<=p-q)
    c=0
    pins=[]
    for v,z in zip(f,word):
        pins.append(X(v,c))
        c=(c+q+z)%p
    assert c==0
    with Solver(name="g4",bootstrap_with=cs) as sol:
        return sol.solve(assumptions=pins)

for T in (1,2,3,4,5,6):
    hist=Counter()
    bylength=Counter()
    first=None
    for i,b in enumerate(blocks):
        if b[0]>T:
            continue
        nd,hist0,miss=extend(b,T)
        hist.update(hist0)
        bylength[b[0],miss is None]+=1
        if miss is not None and first is None:
            first=(i,b[:2],miss)
        if T==4 and b[1]==known:
            f=b[5][0]
            colors=[0,11,22,8,14,15,9,25,7,13,24,26,10,21,23,12,1,16,5,6,17,19,3,4,20,18,2]
            gaps=[(colors[f[(j+1)%7]]-colors[v])%27 for j,v in enumerate(f)]
            if sum(gaps)==4*27:
                gaps=[27-x for x in gaps]
            word=[x-11 for x in gaps]
            assert min(word)>=0 and sum(word)==4 and direct(b[2],f,word,4)
            if miss:
                assert not direct(b[2],*miss,4)
    print("p/q, normalized words per heptagon, number of heptagons by extendible-word "
          "count, block classes by (t,all words extend):",
          (5*T+7,2*T+3),len(words(T)),dict(sorted(hist.items())),
          dict(sorted(bylength.items())),flush=True)
    if first:
        print("first nonextension (not a counterexample): class, (t,F), (rim,gaps):",
              first,flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
