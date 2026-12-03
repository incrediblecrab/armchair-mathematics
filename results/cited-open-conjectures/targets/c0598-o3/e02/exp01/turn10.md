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

def path6(H):
    def dfs(v,blocked,d):
        if d==6:
            return (v,)
        for w in bits(H[v]&~blocked):
            p=dfs(w,blocked|H[v]|(1<<v),d+1)
            if p is not None:
                return (v,)+p
    for v in range(len(H)):
        p=dfs(v,0,1)
        if p is not None:
            return p

def pair_options(H,S,T):
    n=len(H)
    return tuple(e for e in (0,1)
                 if path6(attach(attach(attach(H,S),T|(e<<n)),3<<n)) is None)

def relaxed(C,R,near):
    # Three ordered cops, one robber. C contains only guaranteed moves;
    # R contains all possible robber moves. near contains only guaranteed
    # captures, including own-type capture only if its fiber is a clique.
    n=len(C)
    full=(1<<n)-1
    assert n<=32
    lists=[list(bits(a|(1<<i))) for i,a in enumerate(C)]
    D=max(map(len,lists))
    nb=np.array([v+[v[0]]*(D-len(v)) for v in lists],dtype=np.intp)
    tabs=[]
    for h in range(0,n,8):
        tab=[0]*256
        for z in range(1,256):
            b=z&-z
            j=h+b.bit_length()-1
            tab[z]=tab[z^b]|(R[j]|(1<<j) if j<n else 0)
        tabs.append(np.array(tab,dtype=np.uint32))
    c=np.array(near,dtype=np.uint32)
    safe=np.uint32(full)&~(c[:,None,None]|c[None,:,None]|c[None,None,:])
    E=safe.copy()
    hist=[]
    while True:
        hist.append(sum(int(z).bit_count() for z in E.flat))
        reply=np.zeros_like(E)
        for h,t in enumerate(tabs):
            reply |= t[(E>>(8*h))&255]
        for j in range(3):
            reply=np.bitwise_and.reduce(np.take(reply,nb,axis=j),axis=j+1)
        new=safe&reply
        if np.array_equal(new,E):
            assert not E.any() or np.all(E)
            return hist
        E=new

def audit(name,H,traces):
    n=len(H)
    traces=sorted([0]+list(traces))
    assert len(set(traces))==len(traces)
    q=len(traces)
    opt={(i,j):pair_options(H,traces[i],traces[j])
         for i in range(q) for j in range(i,q)}
    print(name,"traces indexed from 0",traces,
          "P6-free boundary pair option multiplicities",dict(Counter(opt.values())),
          "forced pairs",[(i,j,v) for (i,j),v in opt.items() if len(v)<2],flush=True)
    g=graph(H)
    perms=set()
    for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        images=[sum(1<<f[i] for i in bits(s)) for s in traces]
        perms.add(tuple(1<<traces.index(t) for t in images))
    seen=set()
    totals=Counter()
    bad=[]
    slow=None
    for mask in range(2,1<<q):
        if mask in seen:
            continue
        I=list(bits(mask))
        orb={sum(p[i] for i in I) for p in perms}
        seen.update(orb)
        if any(not opt[i,j] for i,j in combinations(I,2)):
            totals["incompatible subsets"]+=len(orb)
            continue
        base=H
        for i in I:
            base=attach(base,traces[i])
        base=attach(base,((1<<len(I))-1)<<n)
        C=list(base)
        R=list(base)
        for u,w in combinations(range(len(I)),2):
            possible=opt[I[u],I[w]]
            a,b=n+u,n+w
            if 1 in possible:
                R[a]|=1<<b
                R[b]|=1<<a
            if 0 not in possible:
                C[a]|=1<<b
                C[b]|=1<<a
        near=C[:]
        for j in list(range(n))+[len(C)-1]:
            near[j]|=1<<j
        for u,i in enumerate(I):
            if 0 not in opt[i,i]:
                near[n+u]|=1<<(n+u)
        h=relaxed(C,R,near)
        key="abstract evasion" if h[-1] else "uniform three-cop win"
        totals[key,"orbits"]+=1
        totals[key,"labeled type subsets"]+=len(orb)
        if h[-1]:
            bad.append((mask,len(orb),h[-1]))
        elif slow is None or len(h)>len(slow[-1]):
            slow=(mask,h)
    assert len(seen)==(1<<q)-2
    print(name,"arbitrary boundary multiplicities and pair-compatible edges:",
          dict(totals),"slowest win (mask,history)",slow,"unresolved",bad,flush=True)

pairs=list(combinations(range(6),2))
def core(V):
    H=tuple(sum(1<<j for j,t in enumerate(V) if not set(s)&set(t)) for s in V)
    return H,[sum(1<<j for j,s in enumerate(V) if i in s) for i in range(6)]
for name,V in [("KG(6,2) minus 05",[s for s in pairs if s!=(0,5)]),
               ("KG(6,2)",pairs)]:
    H,stars=core(V)
    audit(name,H,stars)
H,stars=core([s for s in pairs if s!=(0,5)])
J=attach(H,stars[5])
audit("deleted core plus old root of type 5",J,[stars[5],stars[5]|(1<<len(H))])
```
