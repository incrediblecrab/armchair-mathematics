```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def attach(H,S):
    n=len(H)
    return tuple(a|(((S>>i)&1)<<n) for i,a in enumerate(H))+(S,)

def graph(H):
    g=nx.empty_graph(len(H))
    g.add_edges_from((i,j) for i,a in enumerate(H) for j in bits(a) if i<j)
    return g

def paths(H):
    L=[[] for _ in range(7)]
    def walk(v,a,w,blocked,k):
        closed=blocked|H[v]|(1<<v)
        L[k].append((a,w^a,w,closed))
        if k<6:
            for t in bits(H[v]&~blocked):
                walk(t,a,w|(1<<t),closed,k+1)
    for i in range(len(H)):
        walk(i,1<<i,1<<i,0,1)
    return L

def models(n,rules):
    U=(1<<(1<<n))-1
    yes=[(U//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    good=U^1
    for inc,exc in rules:
        bad=U
        for i in bits(inc):
            bad &= yes[i]
        for j in bits(exc):
            bad &= ~yes[j]
        good &= ~bad
    return set(bits(good))

def game(H,k,nr):
    n=len(H)
    F=(1<<nr)-1
    cl=[a|(1<<i) for i,a in enumerate(H)]
    nb=[list(bits(a)) for a in cl]
    D=max(map(len,nb))
    nb=np.array([v+[v[0]]*(D-len(v)) for v in nb],dtype=np.intp)
    tabs=[]
    for h in range(0,nr,8):
        tab=[0]*256
        for z in range(1,256):
            b=z&-z
            j=h+b.bit_length()-1
            tab[z]=tab[z^b]|(cl[j]&F if j<nr else 0)
        tabs.append(np.array(tab,dtype=np.uint32))
    safe=np.full((n,)*k,F,dtype=np.uint32)
    for i in range(k):
        dims=[1]*k
        dims[i]=n
        safe &= ~np.asarray(cl,dtype=np.uint32).reshape(dims)
    E=safe.copy()
    hist=[]
    while True:
        hist.append(sum(int(z).bit_count() for z in E.flat))
        reply=np.zeros_like(E)
        for h,t in enumerate(tabs):
            reply |= t[(E>>(8*h))&255]
        for j in range(k):
            reply=np.bitwise_and.reduce(np.take(reply,nb,axis=j),axis=j+1)
        new=safe&reply
        if np.array_equal(new,E):
            assert not E.any() or np.all(E)
            return hist,E
        E=new

def subset_count(H,k,root=None):
    total=0
    for T in combinations(range(len(H)),k):
        W=sum(1<<i for i in T)
        if root is not None and (root not in T or (W&H[root]).bit_count()!=1):
            continue
        if sorted((W&H[i]).bit_count() for i in T)!=[1,1]+[2]*(k-2):
            continue
        seen=1<<T[0]
        for _ in range(k-1):
            t=seen
            for i in bits(seen):
                t|=W&H[i]
            seen=t
        total+=int(seen==W)
    return total

# Every induced subgraph of KG(6,2) is the edge-disjointness graph
# of a simple graph on six labels. The six-vertex atlas includes isolates.
sources=[f for f in nx.graph_atlas_g() if len(f)==6]
assert len(sources)==156
per_order={}
global_stats=Counter()
records=[]
for f in sources:
    V=sorted(tuple(sorted(e)) for e in f.edges())
    n=len(V)
    H=tuple(sum(1<<j for j,w in enumerate(V) if not set(v)&set(w)) for v in V)
    stats=per_order.setdefault(n,Counter())
    stats["source types"]+=1
    if not H or not nx.is_connected(graph(H)):
        continue
    stats["connected"]+=1
    if not game(H,2,n)[0][-1]:
        continue
    assert not game(H,3,n)[0][-1]
    stats["three-cop cores"]+=1
    L=paths(H)
    assert not L[6]
    root=models(n,{(a,b) for a,b,_,_ in L[4]})
    bad6={(a,b) for a,b,_,_ in L[5]}
    for i,j in [(1,4),(2,3)]:
        for a,b,_,closed in L[i]:
            for c,d,w,_ in L[j]:
                if not closed&w:
                    bad6.add((a|c,b|d))
    free=models(n,bad6)
    U=(1<<n)-1
    closed=[a|(1<<i) for i,a in enumerate(H)]
    A=[tuple(1<<V.index(tuple(sorted((fmap[u],fmap[v])))) for u,v in V)
       for fmap in nx.isomorphism.GraphMatcher(f,f).isomorphisms_iter()]
    stars={sum(1<<i for i,w in enumerate(V) if u in w) for u in range(6)}
    seen=set()
    found=False
    for S in sorted(root):
        if S in seen:
            continue
        I=list(bits(S))
        orb={sum(p[i] for i in I) for p in A}
        seen.update(orb)
        assert orb<=root
        h=[0] if any(S|c==U for c in closed) else game(attach(H,S),2,n)[0]
        ok=S in free
        e=bool(h[-1])
        global_stats[ok,e,"trace orbits"]+=1
        global_stats[ok,e,"labeled traces"]+=len(orb)
        if not e:
            continue
        stats["evasive root traces"]+=len(orb)
        stats["evasive and extension P6-free"]+=ok*len(orb)
        stats["evasive nonstar traces"]+=(S not in stars)*len(orb)
        found=True
        records.append((n,not ok,S.bit_count(),V,S,h,len(orb),S in stars))
    assert seen==root
    if found:
        stats["cores with rooted failure"]+=1
for n,stats in sorted(per_order.items()):
    print("order",n,dict(stats))
print("root-valid trace census on all three-cop cores (P6-free,evades):",dict(global_stats))
print("P6-free nonstar failure representatives:",
      [(n,V,s) for n,b,_,V,s,_,_,star in records if not b and not star][:5])
n,b,size,V,S,h,orb,star=min(r for r in records if not r[1])
H=tuple(sum(1<<j for j,w in enumerate(V) if not set(v)&set(w)) for v in V)
J=attach(H,S)
print("smallest core order, then least root degree in this family:",n,size,
      "pair vertices",V,"x-neighbors",[V[i] for i in bits(S)],"is star",star)
print("independent subset counts: K P6, J P6, J P5 ending at x:",
      subset_count(H,6),subset_count(J,6),subset_count(J,5,n))
for k,nr in [(2,n),(2,n+1),(3,n+1)]:
    hist,E=game(J,k,nr)
    print("k, robber domain size",k,nr,"ordered evasion history",hist,
          "final escape locations per ordered opening",
          dict(sorted(Counter(int(z).bit_count() for z in E.flat).items())))
```
