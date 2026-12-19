```python
from itertools import groupby, permutations, product, combinations
from functools import lru_cache
from collections import Counter
from math import comb, lcm
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# A uniform rank-4 (resp. rank-5) family has t4=0: every shattered
# four-set is itself selected (resp. its complement is selected).
# Thus D9>=0 closes such containers with no estimate of trace losses.
# For nonuniform containers, price the two four-probe indicators
# separately, removing redundant ways of killing each indicator.
def bits(X): return sum(1<<int(x) for x in X)
def elems(v):
    while v:
        b=v&-v
        yield b.bit_length()-1
        v-=b
def sub(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s

def search(missing,lo,hi,limit):
    start=monotonic()
    V=[x for x in range(512) if x>>7!=missing]
    U=bits(V)
    ix={x:i for i,x in enumerate(V)}
    v=np.array(V,dtype=np.int16)
    G=csr_matrix(((v[:,None]&v[None,:])==v[:,None]) & (v[:,None]!=v[None,:]))
    nb={x:bits(y for y in V if (x&y) not in (x,y)) for x in V}
    ranks=[bits(x for x in V if x.bit_count()==i) for i in range(10)]
    probes=[(s.bit_count(),[bits(x for x in V if x&s==t) for t in sub(s)],
             (1<<s)|(1<<(511^s))) for s in range(512) if s.bit_count() in (3,4)]
    def typ(x):return x>>7,(x&127).bit_count()
    def key(F):
        groups=[tuple(g) for k,g in groupby(sorted(F,key=typ),key=typ)]
        shape=tuple((typ(g[0]),len(g)) for g in groups)
        sig=min(tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(z for b in order for z in b))
                             for j in range(7)))
                for order in product(*(permutations(g) for g in groups)))
        return shape,sig
    @lru_cache(maxsize=6000)
    def width(P):
        I=[ix[x] for x in elems(P)]
        if not I:return 0
        return len(I)-int(np.count_nonzero(maximum_bipartite_matching(G[I][:,I],perm_type="column")>=0))
    def score(F,L,N):
        fixed=bits(F); full=fixed|L; h=full.bit_count()-N
        val=756+63*35-84*N
        events=Counter()
        for k,cs,am in probes:
            if not all(c&full for c in cs):continue
            groups=[(cs,48 if k==3 else 14)]
            if k==4 and am&full:groups.append((cs+[am],14))
            for g,w in groups:
                val+=w
                E=sorted({c&L for c in g if not c&fixed and (c&L).bit_count()<=h},
                         key=int.bit_count)
                minimal=[]
                for e in E:
                    if not any(z&e==z for z in minimal):
                        minimal.append(e)
                        events[e]+=w
        if not events:return val
        # For an event of size k, each of its i-subsets carries
        # w/C(k,i). A deleted h-set can claim at most C(h,i) entries.
        den=lcm(*(comb(k,i) for k in range(1,h+1) for i in range(1,min(3,k)+1)))
        bysize={}
        pooled=Counter()
        for e,w in events.items():
            k=e.bit_count()
            Gk=bysize.setdefault(k,[Counter() for i in range(min(3,k))])
            A=tuple(elems(e))
            for x in A:pooled[x]+=w*den//k
            for i,c in enumerate(Gk,1):
                for I in combinations(A,i):c[I]+=w*den//comb(k,i)
        loss=min(sum(sorted(pooled.values(),reverse=True)[:h]),
                 sum(min(sum(sorted(c.values(),reverse=True)[:comb(h,i)])
                         for i,c in enumerate(group,1)) for group in bysize.values()))//den
        return val-loss
    seen=set(); ct=Counter(); worst={}; bad=Counter(); ex={}
    def visit(F,P):
        if monotonic()-start>limit:raise TimeoutError
        K=key(F)
        if K in seen:return
        seen.add(K)
        if len(F)+width(P)<lo:return
        ct["width survivors"]+=1
        r=max(range(10),key=lambda j:(P&ranks[j]).bit_count())
        L=P&ranks[r]
        if len(F)+L.bit_count()>=lo:
            if all(x.bit_count()==r for x in F) and r in (4,5):
                ct["uniform nodes closed"]+=1
            else:
                ct["nonuniform nodes evaluated"]+=1
                for n in range(lo,min(hi,len(F)+L.bit_count())+1):
                    m=score(F,L,n)
                    worst[n]=min(worst.get(n,m),m)
                    if m<0:
                        bad[n]+=1
                        ex.setdefault(n,(F,r,L.bit_count(),m))
        sig=[sum(((x>>j)&1)<<i for i,x in enumerate(F)) for j in range(7)]
        cc=[[j for j in range(7) if sig[j]==s] for s in set(sig)]
        ms=[sum(1<<j for j in c) for c in cc]
        pre=[{sum(1<<j for j in c[:i]) for i in range(len(c)+1)} for c in cc]
        for x in elems(P&~L):
            if all((x&m) in a for m,a in zip(ms,pre)):visit(F+(x,),P&nb[x])
    complete=True
    try:visit((),U)
    except TimeoutError:complete=False
    print("forbidden tag / window / complete / seconds",missing,(lo,hi),complete,
          round(monotonic()-start,1),"nodes",len(seen),dict(ct),flush=True)
    print("nonuniform scaled lower bounds",sorted(worst.items()),
          "unclosed counts",sorted(bad.items()),"examples",ex,flush=True)
search(0,94,99,135)
search(1,86,86,105)
```
