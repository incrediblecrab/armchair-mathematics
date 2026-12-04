```python
from itertools import combinations, permutations, product, groupby
from functools import lru_cache
from collections import Counter, defaultdict
from math import lcm, perm, factorial
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# Root on forbidden 00. Bound simultaneous trace loss in a rank
# container by exposing ordered prefixes of the holes of a lost trace.
def bits(A): return sum(1<<int(x) for x in A)
def elems(B):
    while B:
        b=B&-B; B-=b
        yield b.bit_length()-1
def subs(s):
    t=s
    while True:
        yield t
        if not t:return
        t=(t-1)&s

V=list(range(128,512)); U=bits(V)
v=np.array(V,dtype=np.int16)
G=csr_matrix(((v[:,None]&v[None,:])==v[:,None])&(v[:,None]!=v[None,:]))
adj={x:bits(y for y in V if x&y not in (x,y)) for x in V}
ranks=[bits(x for x in V if x.bit_count()==k) for k in range(10)]
probes=[(k,[bits(x for x in V if x&s==t) for t in subs(s)],(1<<s)|(1<<(511^s)))
        for s in range(512) if (k:=s.bit_count()) in (3,4)]
@lru_cache(maxsize=25000)
def width(P):
    I=[x-128 for x in elems(P)]
    if not I:return 0
    return len(I)-int(np.count_nonzero(maximum_bipartite_matching(G[I][:,I],perm_type="column")>=0))
def typ(x):return x>>7,(x&127).bit_count()

def bounds(F,L,N):
    fix=bits(F); full=fix|L; h=full.bit_count()-N
    base=756+63*35-84*N; events=Counter()
    for k,cs,am in probes:
        if not all(c&full for c in cs):continue
        if k==3:g=[(cs,48)]
        elif (fix&am or not (full&cs[0]&~am) or not (full&cs[-1]&~am)):
            # Full or empty trace forces an anchor in every subfamily.
            g=[(cs,28)]
        else:g=[(cs,14)]+([(cs+[am],14)] if full&am else [])
        for group,w in g:
            base+=w
            minimal=[]
            for e in sorted({c&L for c in group if not c&fix and (c&L).bit_count()<=h},
                            key=int.bit_count):
                if all(e&z!=z for z in minimal):
                    minimal.append(e); events[e]+=w
    if not events:return base,0
    D=min(4,max(e.bit_count() for e in events))
    den=lcm(*(perm(k,min(k,D)) for k in range(1,h+1)))
    # cost[p] at level d counts each event over all possible orders of
    # its first d holes, with weight w/(k*(k-1)*...*(k-d+1)).
    items=[(tuple(1<<x for x in elems(e)),w) for e,w in events.items()]
    for depth in range(1,D+1):
        cost=Counter(); term=[Counter() for _ in range(depth)]
        for A,w in items:
            k=len(A)
            if k<depth:
                term[k][sum(A)]+=w*den//factorial(k)
            else:
                q=w*den//perm(k,depth)
                for S in combinations(A,depth):cost[sum(S)]+=q
        for d in reversed(range(depth)):
            children=defaultdict(list)
            for P,w in cost.items():
                z=P
                while z:
                    b=z&-z;z-=b
                    children[P^b].append(w)
            cost=term[d]
            for P,ws in children.items():
                cost[P]+=sum(sorted(ws,reverse=True)[:h-d])
        lower=base-cost[0]//den
        if lower>=0:return lower,depth
    return lower,D

def study(lo,hi,limit):
    start=monotonic(); seen=set(); ct=Counter(); worst={}; bad=Counter(); ex={}
    def visit(F,P):
        if monotonic()-start>limit:raise TimeoutError
        groups=[tuple(g) for k,g in groupby(sorted(F,key=typ),key=typ)]
        shape=tuple((typ(g[0]),len(g)) for g in groups)
        sig0=[sum(((x>>j)&1)<<i for i,x in enumerate(F)) for j in range(7)]
        K=(shape,min(tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(z for b in order for z in b))
                                  for j in range(7)))
                     for order in product(*(permutations(g) for g in groups))))
        if K in seen:return
        seen.add(K)
        if len(F)+width(P)<lo:return
        ct["viable"]+=1
        r=max(range(10),key=lambda j:(P&ranks[j]).bit_count());L=P&ranks[r]
        if all(x.bit_count()==r for x in F) and r in (4,5):
            ct["uniform"]+=1
        else:
            for n in range(lo,min(hi,len(F)+L.bit_count())+1):
                m,d=bounds(F,L,n)
                ct[d]+=1
                worst[n]=min(worst.get(n,m),m)
                if m<0:
                    bad[n]+=1;ex.setdefault(n,(F,r,L.bit_count(),m))
        cc=[[j for j in range(7) if sig0[j]==s] for s in set(sig0)]
        ms=[sum(1<<j for j in c) for c in cc]
        pre=[{sum(1<<j for j in c[:i]) for i in range(len(c)+1)} for c in cc]
        for x in elems(P&~L):
            if all((x&m) in a for m,a in zip(ms,pre)):visit(F+(x,),P&adj[x])
    complete=True
    try:visit((),U)
    except TimeoutError:complete=False
    print("00 window, complete, seconds, nodes", (lo,hi),complete,round(monotonic()-start,1),len(seen),
          "charge-depth counts",dict(ct),"lower bounds",worst,"residual counts",dict(bad),"examples",ex,flush=True)
study(93,94,65)
study(91,92,125)
study(90,90,75)
```
