```python
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def kg(t):
    P = list(combinations(range(t),2))
    A = [sum(1 << j for j,s in enumerate(P) if set(s).isdisjoint(q)) for q in P]
    return P,A

def closure_rules(A):
    # 0-w-a-b-c-d forces a to be missed by w whenever b,c,d are missed.
    rs = set()
    for a in range(len(A)):
        for b in bits(A[a]):
            for c in bits(A[b] & ~A[a] & ~(1 << a)):
                for d in bits(A[c] & ~A[a] & ~A[b] & ~(1 << a)):
                    rs.add(((1 << b)|(1 << c)|(1 << d),1 << a))
    return rs

def close(m,rs):
    trace = [m.bit_count()]
    while True:
        z = m
        for req,forced in rs:
            if req & m == req:
                z |= forced
        if z==m:
            return z,tuple(trace)
        m=z
        trace.append(m.bit_count())

# Bounded certificates for propagation to every t, not extrapolation.
# Any induced P3 of missed pairs uses five symbols. Once all pairs on
# U (|U|>=5) are missed, a missed pair q not within U enlarges U.
# To prove each required new pair {u,z}, restrict to five symbols of U
# containing u and any endpoint of q already in U.
for t in (5,6,7):
    P,A=kg(t)
    rs=closure_rules(A)
    F=(1<<len(P))-1
    traces=Counter()
    if t==5:
        for i,k in combinations(range(len(P)),2):
            if A[i]>>k&1:
                continue
            for j in bits(A[i]&A[k]):
                z,tr=close((1<<i)|(1<<j)|(1<<k),rs)
                assert z==F
                traces[tr]+=1
    else:
        base=sum(1<<j for j,q in enumerate(P) if max(q)<5)
        for j,q in enumerate(P):
            if set(q)-set(range(5)) == set(range(5,t)):
                z,tr=close(base|(1<<j),rs)
                assert z==F
                traces[tr]+=1
    print("propagation certificate t, implications, traces:",t,len(rs),dict(traces))

# Check the only nontrivial multi-boundary case of the all-t argument.
# If at least two symbols lie outside the missed support U, their pair
# dominates KG(U,2). With one outside symbol x, the boundary mask is
# exactly the star at x. Different stars MUST be adjacent for t>=6.
P,A=kg(6)
W0,W1,O=len(P),len(P)+1,len(P)+2
H=A[:]+[0]*3
def edge(i,j):
    H[i]|=1<<j
    H[j]|=1<<i
for w,s in [(W0,0),(W1,1)]:
    edge(w,O)
    for i,q in enumerate(P):
        if s in q:
            edge(i,w)
path=[P.index(q) for q in [(2,3),(4,5),(0,2)]]+[W0,O,W1]
assert all(bool(H[path[i]]>>path[j]&1)==(j==i+1) for i,j in combinations(range(6),2))
print("different nonadjacent stars: P6 =",[(P[v] if v<len(P) else {W0:'w0',W1:'w1',O:'root'}[v]) for v in path])
# Parking w0 now seals K: every different-star exit is adjacent to
# w0; every same-star exit requires coming FROM an already guarded
# pair. An internal cop on 01 leaves only pairs 1j, independent.
for t in (5,6,7,8):
    P,A=kg(t)
    rem=[i for i,q in enumerate(P) if 0 not in q and not A[P.index((0,1))]>>i&1]
    assert all(not A[i]>>j&1 for i,j in combinations(rem,2))
    print("sealed independent residual t,size:",t,len(rem))

# How much more is there to test if K is only an INDUCED SUBGRAPH
# of KG(t,2)? Enumerate symbol graphs up to isomorphism through t=7;
# remove isolated symbols to avoid duplication across successive t.
def two_evade(A):
    n=len(A)
    N=np.array([s|(1<<v) for v,s in enumerate(A)],dtype=np.uint32)
    nb=[list(bits(int(s))) for s in N]
    D=np.uint32((1<<n)-1)&~(N[:,None]|N[None,:])
    while True:
        if np.any(D==0):
            return False
        E=np.zeros_like(D)
        for i in range(n):
            E|=((D>>i)&1)*N[i]
        L=np.stack([np.bitwise_and.reduce(E[B],axis=0) for B in nb])
        E&=0
        for j,B in enumerate(nb):
            E[:,j]=np.bitwise_and.reduce(L[:,B],axis=1)
        E&=D
        if np.array_equal(D,E):
            return True
        D=E

counts=Counter()
hard_orders=Counter()
for g in nx.graph_atlas_g():
    t=len(g)
    if t<4 or min(dict(g.degree()).values())==0:
        continue
    P=[tuple(sorted(e)) for e in g.edges()]
    A=[sum(1<<j for j,s in enumerate(P) if set(s).isdisjoint(q)) for q in P]
    F=(1<<len(A))-1
    reached=1
    while True:
        nxt=reached
        for i in bits(reached):
            nxt|=A[i]
        if nxt==reached:
            break
        reached=nxt
    if reached!=F:
        continue
    counts[t,"connected"]+=1
    if two_evade(A):
        counts[t,"intrinsically three-cop"]+=1
        hard_orders[t,len(P)]+=1
print("induced K census by nonisolated symbol count:",sorted(counts.items()))
print("three-cop K by (symbols,vertices):",sorted(hard_orders.items()))
```
