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

def masks(g):
    return tuple(sum(1 << j for j in g[i]) for i in range(len(g)))

def graph(H):
    g = nx.empty_graph(len(H))
    g.add_edges_from((i,j) for i,a in enumerate(H) for j in bits(a) if i<j)
    return g

def attach(H,S):
    n = len(H)
    return tuple(a | (((S >> i) & 1) << n) for i,a in enumerate(H)) + (S,)

def paths(H, starts=None):
    counts = [0]*6
    def dfs(v,forbidden,k):
        counts[k-1] += 1
        if k<6:
            later = forbidden | H[v] | (1 << v)
            for w in bits(H[v] & ~forbidden):
                dfs(w,later,k+1)
    for i in range(len(H)) if starts is None else starts:
        dfs(i,0,1)
    return counts

def game(H,k,nr):
    n = len(H)
    F = (1 << nr)-1
    assert n <= 63
    cl = [a | (1 << i) for i,a in enumerate(H)]
    nb = [list(bits(a)) for a in cl]
    D = max(map(len,nb))
    nb = np.array([a+[a[0]]*(D-len(a)) for a in nb],dtype=np.intp)
    tabs = []
    for h in range(0,nr,8):
        t = [0]*256
        for z in range(1,256):
            b = z & -z
            j = h+b.bit_length()-1
            t[z] = t[z^b] | (cl[j]&F if j<nr else 0)
        tabs.append(np.array(t,dtype=np.uint64))
    safe = np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims = [1]*k
        dims[i] = n
        safe &= ~np.asarray(cl,dtype=np.uint64).reshape(dims)
    E = safe.copy()
    hist = []
    while True:
        hist.append(sum(int(z).bit_count() for z in E.flat))
        reply = np.zeros_like(E)
        for h,t in enumerate(tabs):
            reply |= t[(E >> (8*h)) & 255]
        for j in range(k):
            reply = np.bitwise_and.reduce(np.take(reply,nb,axis=j),axis=j+1)
        new = safe & reply
        if np.array_equal(new,E):
            return hist, int(np.count_nonzero(E)), n**k
        E = new

def domination(H):
    U = (1<<len(H))-1
    cl = [a|(1<<i) for i,a in enumerate(H)]
    for k in range(1,6):
        for T in combinations(range(len(H)),k):
            z = 0
            for i in T:
                z |= cl[i]
            if z==U:
                return T

def bounded_schedule(H,P):
    # Check every robber start, then every legal robber response, for
    # a common opening P and a common redeployment Q for all safe starts.
    p,q,r,x = P
    cl = [a|(1<<i) for i,a in enumerate(H)]
    U = (1<<len(H))-1
    assert (cl[p]>>x)&1 and (cl[q]>>p)&1
    safe_starts = U & ~(cl[p]|cl[q]|cl[r])
    after = cl[x]|cl[p]|cl[r]
    escapes = {t:list(bits(cl[t] & ~after)) for t in bits(safe_starts)}
    return list(bits(safe_starts)),escapes

V = [v for v in combinations(range(6),2) if v!=(0,5)]
F = masks(nx.from_graph6_bytes(b"EYWO"))
def example(markers):
    # Inflate marked pairs to separate copies of the SAME rigid six-vertex
    # graph. Every other pair gets a singleton fiber. Disjoint pairs are
    # completely joined; intersecting different pairs have no edges.
    labels = [(v,j) for v in V for j in range(len(F) if v in markers else 1)]
    K = tuple(sum(1<<b for b,(w,j) in enumerate(labels)
                  if not set(v)&set(w) or (w==v and v in markers and F[i]>>j&1))
              for v,i in labels)
    n = len(K)
    S = [sum(1<<i for i,(v,j) in enumerate(labels) if h in v) for h in (0,5)]
    # x,y are adjacent; v has exactly the two neighbors x,y and misses K.
    G = attach(attach(attach(K,S[0]),S[1]|(1<<n)),3<<n)
    for h,t in zip((0,5),S):
        J = attach(K,t)
        assert not paths(J,[n])[4] and not paths(J)[5]
        ev = game(J,2,n)
        print("markers",markers,"root type",h,"restricted two-cop history/openings",
              ev,flush=True)
        assert ev[1]==ev[2]
    g = graph(G)
    assert nx.is_connected(g)
    au = sum(1 for _ in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    p,q,r = [labels.index((a,0)) for a in ((0,1),(2,3),(4,5))]
    safe,esc = bounded_schedule(G,(p,q,r,n))
    assert not any(esc.values())
    pc = paths(G)
    assert pc[-1]==0
    print("multiple-neighbor completion","order",len(G),"|Aut|",au,
          "ordered P1..P6",pc,"minimum dominating set",domination(G),
          "two-cop unrestricted",game(G,2,len(G)),
          "three-cop unrestricted",game(G,3,len(G)),
          "opening/redeployment",(p,q,r),(n,p,r),
          "safe robber starts and safe replies",esc,
          "graph6",nx.to_graph6_bytes(g,header=False).strip().decode(),flush=True)
    if markers:
        assert au==1

example(())
example(((0,1),(1,2),(2,3)))
```
