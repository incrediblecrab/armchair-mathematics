```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np

def swap89(x):
    return (x & 255) | ((x & 256) << 1) | ((x & 512) >> 1)

base = [
    (0, (7,56,19,44,82,164,35,42,84,112,134,148,259,784,772,388,336,800,296,770)),
    (1, (7,56,19,100,26,164,28,35,70,84,162,176,259,784,772,324,280,800,416,770)),
    (1, (7,56,19,100,26,164,28,35,98,112,134,148,259,784,772,388,280,800,352,770)),
]
cases = [(h, tuple(sorted(map(swap89,V))) if sw else tuple(sorted(V)))
         for h,V in base for sw in (False,True)]
assert len(set(cases)) == 6
for h,V in base:
    assert all(swap89(x)==x for x in V[:6])
# The automorphism (8 9) fixes the seed pointwise and supplies the
# unprinted fourth seed-1 leaf. Verify its properties directly as well.

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def verify(V):
    n=len(V); F=(1<<n)-1
    assert len(set(V))==n and all(v.bit_count()==3 and 0<v<1024 for v in V)
    A=[sum(1<<j for j,w in enumerate(V) if not v&w) for v in V]
    N=[v|1<<i for i,v in enumerate(A)]
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i,j) for i,j in combinations(range(n),2) if A[i]>>j&1)
    assert nx.is_connected(G)
    oriented=[0]*6
    def extend(v,allowed,d):
        oriented[d-1]+=1
        if d<6:
            for w in bits(A[v]&allowed):
                extend(w,allowed&~A[v],d+1)
    for i in range(n):
        extend(i,F^(1<<i),1)
    # Independent P6 audit: a connected six-set with this degree
    # sequence is precisely an induced path, in either orientation.
    copies=0
    for s in combinations(range(n),6):
        z=sum(1<<v for v in s)
        if sorted((A[v]&z).bit_count() for v in s)!=[1,1,2,2,2,2]:
            continue
        if nx.is_connected(G.subgraph(s)): copies+=1
    assert 2*copies==oriented[-1]
    pairholes=Counter()
    for i,j in combinations(range(n),2):
        R=list(bits(F&~(N[i]|N[j])))
        pairholes[bool(A[i]>>j&1),not nx.is_chordal(G.subgraph(R))]+=1
    def safe(c):
        r=F
        for i in c:r&=~N[i]
        return r
    for k in range(1,n+1):
        dom=next((c for c in combinations(range(n),k) if not safe(c)),None)
        if dom is not None:break
    print("order/edges", (n,G.number_of_edges()), "oriented induced paths",oriented,
          "P6 six-sets",copies,"diameter",nx.diameter(G))
    print("pair counts (edge, residual contains hole)",sorted(pairholes.items()),
          "minimum dominating set (masks)",tuple(V[i] for i in dom))

    def solve(k):
        # Ordered tensor for independent simultaneous moves; count each
        # cop multiset once in the trace by restricting to sorted indices.
        cs=list(combinations_with_replacement(range(n),k))
        ix=tuple(np.array([c[i] for c in cs],dtype=int) for i in range(k))
        D=np.full((n,)*k,F,dtype=np.uint32)
        for axis in range(k):
            shape=[1]*k;shape[axis]=n
            D &= np.array([F&~x for x in N],dtype=np.uint32).reshape(shape)
        assert [int(x) for x in D[ix]]==[safe(c) for c in cs]
        trace=[]
        while True:
            d=[int(x) for x in D[ix]]
            trace.append((sum(x.bit_count() for x in d),sum(bool(x) for x in d)))
            reply=np.zeros_like(D)
            for r in range(n):
                reply |= ((D & N[r])!=0).astype(np.uint32) << r
            for axis in range(k):
                a=np.moveaxis(reply,axis,0)
                b=np.empty_like(a)
                for v in range(n):
                    b[v]=np.bitwise_and.reduce(a[list(bits(N[v]))],axis=0)
                reply=np.moveaxis(b,0,axis)
            E=D&reply
            if np.array_equal(E,D): break
            D=E
        return len(cs),trace,all(d)
    sol=[solve(k) for k in (1,2,3)]
    print("unrestricted fixed points (multisets, [(safe states, nonempty fibers)], robber wins):",sol)
    return G,tuple(oriented),sol

classes=[]
for i,(h,V) in enumerate(cases):
    print("candidate",i+1,"seed",h,"masks",V,flush=True)
    G,p,sol=verify(V)
    for j,(H,oldp,olds) in enumerate(classes):
        if nx.is_isomorphic(G,H):
            assert (p,sol)==(oldp,olds)
            print("isomorphism class",j+1,flush=True)
            break
    else:
        classes.append((G,p,sol))
        print("new isomorphism class",len(classes),flush=True)
print("distinct unlabelled candidate graphs:",len(classes))
```
