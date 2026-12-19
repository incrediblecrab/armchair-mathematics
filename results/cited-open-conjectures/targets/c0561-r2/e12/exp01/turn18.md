```python
from itertools import permutations
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# A failure has an unanchored shattered four-probe. Its full witness
# has rank >=5, and its empty witness has rank <=4. Force both before
# branching, retaining only pairs that can witness the SAME probe.
def bits(A): return sum(1 << int(x) for x in A)
def elems(B):
    while B:
        b=B&-B; B-=b
        yield b.bit_length()-1
V=list(range(128,512)); U=bits(V)
v=np.array(V,dtype=np.int16)
G=csr_matrix(((v[:,None]&v[None,:])==v[:,None]) & (v[:,None]!=v[None,:]))
comp={x:bits(y for y in V if (x&y) in (x,y)) for x in V}
nb={x:U^c for x,c in comp.items()}
ranks=[bits(x for x in V if x.bit_count()==k) for k in range(10)]
Ptab=np.array([[sum(1<<p[j] for j in range(7) if a>>j&1) for a in range(128)]
               for p in permutations(range(7))],dtype=np.uint8).T.copy()
def key(F):
    groups=defaultdict(list)
    for x in F:groups[(x>>7,(x&127).bit_count())].append(x&127)
    live=np.arange(5040); sig=[]
    for typ,A in sorted(groups.items(),key=lambda z:(len(z[1]),z[0])):
        sig.extend((*typ,len(A)))
        if len(live)==1:
            sig.extend(sorted(int(Ptab[a,live[0]]) for a in A));continue
        X=Ptab[A][:,live]
        if len(A)>1:X.sort(axis=0)
        for i in range(len(A)):
            row=X[i]
            w=row.min();sig.append(int(w))
            keep=row==w
            if not keep.all():live=live[keep];X=X[:,keep]
    return tuple(sig)
def stabilizer_candidates(F,P):
    sig=[sum(((x>>j)&1)<<i for i,x in enumerate(F)) for j in range(7)]
    cells=[[j for j in range(7) if sig[j]==s] for s in set(sig)]
    for c in cells:
        for i,j in zip(c,c[1:]):
            P &= ~bits_by_order[i,j]
    return P
bits_by_order={(i,j):bits(x for x in V if x>>j&1 and not x>>i&1)
               for i in range(7) for j in range(7) if i!=j}
@lru_cache(maxsize=24000)
def cover(P):
    I=list(elems(P))
    if not I:return ()
    J=np.asarray(I)-128
    match=maximum_bipartite_matching(G[J][:,J],perm_type="column")
    heads=set(range(len(I)))-set(match)
    ans=[]
    for i in heads:
        # x removes this entire parent chain iff it is comparable to
        # EVERY point on the chain. Store the bitset of such x.
        c=U
        while i>=0:
            c&=comp[I[i]];i=match[i]
        ans.append(c)
    return tuple(ans)
def possible_children(C,slack,P):
    # Simultaneously count, for every x, chains killed by forcing x.
    carry=[]
    for c in C:
        v=c&P;i=0
        while v:
            if i==len(carry):carry.append(v);break
            old=carry[i];carry[i]=old^v;v&=old;i+=1
    equal=P; gt=0
    if slack >= 1<<len(carry):return P
    for i in reversed(range(len(carry))):
        if slack>>i&1:equal&=carry[i]
        else:gt|=equal&carry[i];equal&=~carry[i]
    return P&~gt

# Exact prerequisites for a strict failure, from the integer duals.
need4=[5,6,6,7,7,7,9,15,23]; need5=[4,4,5,5,5,5,5,6,6]
def go(lo,hi,limit):
    start=monotonic();seen=set();ct=Counter();left=Counter();examples={}
    def visit(F,P):
        if monotonic()-start>limit:raise TimeoutError
        K=key(F)
        if K in seen:return
        seen.add(K)
        C=cover(P); w=len(F)+len(C)
        if w<lo:return
        ct["width survivors"]+=1
        r=max(range(10),key=lambda j:(P&ranks[j]).bit_count())
        L=P&ranks[r]
        for n in range(lo,min(hi,len(F)+L.bit_count())+1):
            # For this container every member outside r is already forced.
            off=sum(x.bit_count()!=r for x in F)
            needed=(need4 if r==4 else need5)[n-86] if r in (4,5) else 0
            if off<needed:ct["rank-size cases closed"]+=1
            else:
                left[n]+=1
                examples.setdefault(n,[]); ex=examples[n]
                if len(ex)<4:ex.append((tuple(sorted(F)),r,L.bit_count(),off))
        P0=stabilizer_candidates(F,P&~L)
        for x in elems(possible_children(C,w+1-lo,P0)):
            visit(F+(x,),P&nb[x])
    done=True
    try:
        # Asymmetric singleton root tags are deliberately not identified.
        for x in elems(stabilizer_candidates((),U&sum(ranks[:5]))):
            for y in elems(stabilizer_candidates((x,),nb[x]&sum(ranks[5:]))):
                if (y&~x).bit_count()>=4:
                    ct["full/empty roots"]+=1
                    visit((x,y),nb[x]&nb[y])
    except TimeoutError:done=False
    print("00, window/complete/seconds", (lo,hi),done,round(monotonic()-start,1),
          "orbit nodes",len(seen),"counts",dict(ct),"unresolved size cases",dict(left),
          "examples",examples,flush=True)
go(92,94,105)
go(90,91,105)
go(89,89,55)
```
