```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np
from time import monotonic

start = monotonic()
E = list(combinations(range(4), 2))
perms = list(permutations(range(4)))
def image(m, p):
    return sum(1 << p[i] for i in range(4) if m >> i & 1)
def aut(T):
    return [p for p in perms if {tuple(sorted((p[i],p[j]))) for i,j in T} == T]

def inspect(name,T):
    T = set(T)
    nb = [sum(1<<j for j in range(4) if tuple(sorted((i,j))) in T) for i in range(4)]
    M = [m for m in range(16) if not any((m>>i & m>>j & 1) for i,j in T)]
    L = len(M)
    hit = np.array([[int(bool(a&d)) for d in M] for a in M],dtype=np.int16)
    bit = np.array([[(m>>i)&1 for i in range(4)] for m in M],dtype=np.int16)
    k = bit.sum(axis=1).astype(np.int16)
    # Reserve one empty mask on each side. All other eight masks are unordered.
    rows = np.array(list(combinations_with_replacement(range(L),8)),dtype=np.int8)
    W = np.array([(rows==i).sum(axis=1)+(i==0) for i in range(L)],dtype=np.int16).T
    H = W@hit
    ok = np.all(H>=k,axis=1)  # independence number on one side together with T
    W,H=W[ok],H[ok]
    X=W@bit
    S=X.sum(axis=1)
    ok=S>=10-len(T)  # Eblue <= 81+|E(T)|+sum(side mask sizes) by Hall on other side
    W,H,X,S = W[ok],H[ok],X[ok],S[ok]
    actions = [[M.index(image(m,p)) for m in M] for p in aut(T)]
    canonical = np.ones(len(W),dtype=bool)
    # Lex minimum multiplicity vector under automorphisms of T.
    for q in actions:
        V=W[:,q]
        j=(W!=V).argmax(axis=1)
        canonical &= W[np.arange(len(W)),j]<=V[np.arange(len(W)),j]
    supp=(W>0)@(1<<np.arange(L))
    # For maximal graphs, an absent t--a needs a common neighbor in T or D.
    bad=[]
    for a in M:
        bad.append([sum(1<<j for j,d in enumerate(M) if not (a&d) and (d>>t)&1)
                    for t in range(4) if not ((a>>t)&1) and not (nb[t]&a)])
    def supported(s):
        return sum(1<<i for i in range(L) if all(s&wit for wit in bad[i]))
    valid=np.array([supported(s) for s in range(1<<L)],dtype=np.int32)
    commonT=[]
    for i,j in E:
        if (i,j) not in T and not nb[i]&nb[j]:
            commonT.append(sum(1<<u for u,m in enumerate(M) if (m>>i)&(m>>j)&1))
    caps=np.array([9-n.bit_count() for n in nb],dtype=np.int16)
    ans=Counter()
    sample=None
    for i in np.flatnonzero(canonical):
        si=supp[i]
        J=np.flatnonzero(((supp & ~valid[si])==0) & ((si & ~valid[supp])==0)
                         & np.all(X<=caps-X[i],axis=1))
        if not len(J): continue
        for z in commonT:
            if not (si&z):
                J=J[(supp[J]&z)!=0]
        if not len(J): continue
        ec=81+len(T)+S[i]+S[J]-W[J]@H[i]
        J,ec=J[ec>=91],ec[ec>=91]
        for j,e in zip(J,ec):
            a,d=tuple(W[i]),tuple(W[j])
            if any((tuple(W[i,q]),tuple(W[j,q]))<(a,d) or
                   (tuple(W[j,q]),tuple(W[i,q]))<(a,d) for q in actions): continue
            # Exact independence test: choose T subset u, any collection of D types
            # having no blue neighbor in u, and all compatible A types.
            good=True
            for u in M:
                ds=[h for h,m in enumerate(M) if W[j,h] and not (m&u)]
                aa=sum(1<<h for h,m in enumerate(M) if W[i,h] and not (m&u))
                fromD=[sum(1<<v for v in range(L) if M[v]&M[h]) for h in ds]
                def independent(h,left,n):
                    if n+sum(a[v] for v in range(L) if left>>v&1)>9: return True
                    return any(independent(r+1,left&fromD[r],n+int(d[ds[r]]))
                               for r in range(h,len(ds)))
                if independent(0,aa,u.bit_count()):
                    good=False
                    break
            if good:
                ans[int(e)]+=1
                if sample is None:
                    sample=([int(x) for x in a],[int(x) for x in d])
    print(name,"masks",M,"side multisets",len(W),"first-side reps",int(canonical.sum()),
          "maximal anchored profiles by blue edges",dict(sorted(ans.items())),
          "example",sample,"seconds",round(monotonic()-start,1),flush=True)

inspect("C4",[(0,1),(1,2),(2,3),(0,3)])
inspect("P4",[(0,1),(1,2),(2,3)])
inspect("K1,3",[(0,1),(0,2),(0,3)])
inspect("2K2",[(0,1),(2,3)])
```
