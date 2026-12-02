```python
from itertools import combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
from math import comb, gcd
import networkx as nx
import numpy as np

# Layers A -> X -> B -> Y -> A, with |A|=|B|=2.
# For each middle vertex record its nonempty predecessor and successor masks.
types = list(product((1,2,3), repeat=2))
bits = lambda m: [i for i in range(2) if (m>>i)&1]
rel = [sum(1<<(2*i+j) for i in bits(I) for j in bits(O)) for I,O in types]
swap = [types.index((O,I)) for I,O in types]
sizes = range(2,6)
profiles, reach, code, revcode = {}, {}, {}, {}
for a in sizes:
    profiles[a] = np.array([p for p in combinations_with_replacement(range(9),a)
                            if all(any(types[t][side] & bit for t in p)
                                   for side in (0,1) for bit in (1,2))])
    reach[a] = np.bitwise_or.reduce(np.array(rel)[profiles[a]],axis=1)
    code[a] = (1 << (4*profiles[a])).sum(axis=1)
    revcode[a] = (1 << (4*np.array(swap)[profiles[a]])).sum(axis=1)

strong = np.array([[all(any((p>>(2*i+j)) & (q>>(2*j+1-i)) & 1
                            for j in range(2)) for i in range(2))
                    for q in range(16)] for p in range(16)])

@lru_cache(None)
def priority(key):
    # In the underlying graph, X and Y have no mutual edges. This key is
    # their combined neighbor-mask multiset on the four labelled terminals.
    U = nx.Graph()
    U.add_nodes_from(range(4))
    v = 4
    for t,(I,O) in enumerate(types):
        for _ in range((key>>(4*t))&15):
            U.add_edges_from((v,i) for i in bits(I))
            U.add_edges_from((v,2+i) for i in bits(O))
            v += 1
    return nx.is_biconnected(U) and not nx.check_planarity(U)[0]

@lru_cache(None)
def kernel(a,k):
    # Normalize each 2-vertex layer to min=0; d denotes second minus first.
    # Strong connectivity of its one-lap projection implies |d|<=k:
    # on two vertices both cross-arcs must be present in that projection.
    D = np.arange(-k,k+1)
    V = np.array([np.maximum(-D,0),np.maximum(D,0)])
    q = np.arange(k+1)[:,None,None]
    H = []
    for I,O in types:
        lo = V[bits(O)].max(axis=0)
        hi = V[bits(I)].min(axis=0)
        H.append(np.maximum(0,1+q+hi[None,:,None]-lo[None,None,:]))
    H = np.array(H,dtype=np.int64)
    P = profiles[a]
    F = H[P[:,0]].copy()
    for col in P[:,1:].T:
        F *= H[col]
    # q = previous layer minimum minus next minimum, plus the wrap budget.
    # Each q>=0 since a previous minimum has a path to the next layer.
    # The two q's sum to k, and pinning the root fixes both absolute minima.
    R = np.ascontiguousarray(F[:,::-1].swapaxes(2,3))
    return F.reshape(len(P),-1), R.reshape(len(P),-1)

def direct(p,q,k):
    arcs = []
    for seg,ts in enumerate((p,q)):
        u,v = (0,2) if seg==0 else (2,0)
        for j,t in enumerate(ts,4+(len(p) if seg else 0)):
            I,O = types[t]
            arcs.extend((u+i,j,0) for i in bits(I))
            arcs.extend((j,v+i,k*seg) for i in bits(O))
    n = 4+len(p)+len(q)
    def visit(lo,hi):
        while True:
            changed = False
            for i,j,w in arcs:
                if hi[j]>hi[i]+w:
                    hi[j]=hi[i]+w
                    changed=True
                if lo[i]<lo[j]-w:
                    lo[i]=lo[j]-w
                    changed=True
                if lo[i]>hi[i] or lo[j]>hi[j]:
                    return 0
            if not changed:
                break
        free = [i for i in range(n) if lo[i]<hi[i]]
        if not free:
            return 1
        i = min(free,key=lambda i:hi[i]-lo[i])
        z = 0
        for x in range(lo[i],hi[i]+1):
            l,h=lo[:],hi[:]
            l[i]=h[i]=x
            z+=visit(l,h)
        return z
    return visit([0]+[-n*k]*(n-1),[0]+[n*k]*(n-1))

@lru_cache(None)
def negrooted(g):
    def trim(p):
        while p and not p[-1]:
            p.pop()
        if p:
            b = gcd(*p)
            if b>1:
                p=[x//b for x in p]
        return p
    f=trim(list(g))
    if len(f)<3:
        return True
    seq=[f,trim([i*f[i] for i in range(1,len(f))])]
    while True:
        a,b=seq[-2:]
        a=a[:]
        while len(a)>=len(b):
            d=len(a)-len(b)
            c=a[-1] if b[-1]>0 else -a[-1]
            a=[abs(b[-1])*x for x in a]
            for j,y in enumerate(b):
                a[d+j]-=c*y
            a=trim(a)
        if not a:
            break
        seq.append([-x for x in a])
    def changes(v):
        signs=[x>0 for x in v if x]
        return sum(i!=j for i,j in zip(signs,signs[1:]))
    roots=changes([(-1)**(len(p)-1)*p[-1] for p in seq])-changes([p[0] for p in seq])
    return roots==len(f)-len(seq[-1])

eulerg = {2:[1],3:[1,2],4:[1,8],5:[1,22,16]}
first_nonreal = None
for a in sizes:
    for b in range(a,6):
        n,s=4+a+b,a+b
        K=s//2
        dense=list(map(int,np.convolve(eulerg[a],eulerg[b])))
        dense+= [0]*(K+1-len(dense))
        hist=Counter()
        stats=Counter()
        mins=None
        positive_top=None
        for lo in range(0,len(profiles[a]),32):
            sl=slice(lo,lo+32)
            ok=strong[reach[a][sl,None],reach[b][None,:]]
            keys=code[a][sl,None]+revcode[b][None,:]
            uniq,idx=np.unique(keys,return_inverse=True)
            selected=np.array([priority(int(u)) for u in uniq])[idx].reshape(keys.shape)&ok
            L=[np.ones(ok.shape,dtype=np.int64)]
            for k in range(1,K+1):
                # Bounds every partial sum of the nonnegative integer dot product.
                assert (k+1)*(2*k+1)**(2+a+b)<2**63
                L.append(kernel(a,k)[0][sl] @ kernel(b,k)[1].T)
            G=[]
            for i in range(K+1):
                terms=[comb(n,j)*int(L[i-j].max()) for j in range(i+1)]
                terms += [comb(s-2*j,i-j)*int(np.abs(g).max()) for j,g in enumerate(G)]
                assert sum(terms)<2**63
                h=sum((-1)**j*comb(n,j)*L[i-j] for j in range(i+1))
                G.append(h-sum(comb(s-2*j,i-j)*g for j,g in enumerate(G)))
            neg=ok & np.logical_or.reduce([v<0 for v in G])
            if neg.any():
                i,j=np.argwhere(neg)[0]
                p,q=profiles[a][lo+i],profiles[b][j]
                print("NEGATIVE",a,b,[types[t] for t in p],[types[t] for t in q],
                      "L",[int(x[i,j]) for x in L],"gamma",[int(x[i,j]) for x in G],
                      "independent",[direct(p,q,k) for k in range(K+1)],flush=True)
                raise SystemExit
            stats['strong']+=int(ok.sum())
            stats['nonplanar_biconnected']+=int(selected.sum())
            stats['below_dense_strong']+=int((ok&np.logical_or.reduce(
                [x<v for x,v in zip(G,dense)])).sum())
            if selected.any():
                gg=np.stack([x[selected] for x in G],axis=1)
                m=gg.min(axis=0)
                mins=m if mins is None else np.minimum(mins,m)
                stats['zero_top']+=int((gg[:,-1]==0).sum())
                stats['other_zeros']+=int((gg[:,1:-1]==0).sum())
                nonzero=gg[:,-1][gg[:,-1]>0]
                if len(nonzero):
                    val=int(nonzero.min())
                    positive_top=val if positive_top is None else min(positive_top,val)
                for row in gg.tolist():
                    hist[tuple(row)]+=1
                if first_nonreal is None:
                    for g in set(map(tuple,gg.tolist())):
                        if not negrooted(g):
                            i,j=np.argwhere(selected&np.logical_and.reduce(
                                [x==z for x,z in zip(G,g)]))[0]
                            first_nonreal=(a,b,[types[t] for t in profiles[a][lo+i]],
                                           [types[t] for t in profiles[b][j]],
                                           [int(x[i,j]) for x in L],g)
                            break
            if lo==0 and a==b==3:
                i,j=np.argwhere(ok)[0]
                p,q=profiles[a][i],profiles[b][j]
                assert [direct(p,q,k) for k in range(K+1)]==[int(x[i,j]) for x in L]
        print((2,a,2,b),dict(stats),"priority_min",None if mins is None else mins.tolist(),
              "min_positive_top",positive_top,"profiles",len(hist),
              "priority_nonreal",sum(c for g,c in hist.items() if not negrooted(g)),
              flush=True)
print("first_nonreal",first_nonreal)
```
