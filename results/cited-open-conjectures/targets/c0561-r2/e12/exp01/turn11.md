```python
from collections import Counter
from itertools import groupby, permutations, product
from functools import lru_cache
from math import lcm
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# One missing pair, forbidden 00, sizes 90--94. For a rank container
# that fails the deletion charge, branch on a genuinely missing trace:
# either only singleton deletion events fire, or one whole nonsingleton
# trace cell is deleted. This avoids branching on individual holes.
def bits(X): return sum(1 << x for x in X)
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

V=list(range(128,512))
U=bits(V)
v=np.array(V,dtype=np.int16)
G=csr_matrix(((v[:,None]&v[None,:])==v[:,None]) & (v[:,None]!=v[None,:]))
nb={x:bits(y for y in V if (x&y) not in (x,y)) for x in V}
ranks=[bits(x for x in V if x.bit_count()==k) for k in range(10)]
probes=[(k,[bits(x for x in V if x&s==t) for t in sub(s)],(1<<s)|(1<<(511^s)))
        for s in range(512) if (k:=s.bit_count()) in (3,4)]
@lru_cache(maxsize=25000)
def width(P):
    I=[x-128 for x in elems(P)]
    if not I:return 0
    return len(I)-int(np.count_nonzero(maximum_bipartite_matching(G[I][:,I],perm_type="column")>=0))

def typ(x): return x>>7,(x&127).bit_count()
def key(F):
    groups=[tuple(g) for k,g in groupby(sorted(F,key=typ),key=typ)]
    shape=tuple((typ(g[0]),len(g)) for g in groups)
    sig=min(tuple(sorted(sum(((x>>j)&1)<<i for i,x in enumerate(z for b in order for z in b))
                         for j in range(7)))
            for order in product(*(permutations(g) for g in groups)))
    return shape,sig

def study(lo,hi,limit):
    start=monotonic(); seen=set(); ct=Counter(); bad=Counter(); ex={}
    def clock():
        if monotonic()-start>limit:raise TimeoutError
    def certify(F,L,N):
        fixed=bits(F); memo={}
        def solve(L,depth):
            if L in memo:return memo[L]
            clock()
            full=fixed|L; h=full.bit_count()-N
            val=756+63*35-84*N
            events=Counter()
            for k,cs,am in probes:
                if not all(c&full for c in cs):continue
                gs=[(cs,48 if k==3 else 14)]
                if k==4 and am&full:gs.append((cs+[am],14))
                for g,w in gs:
                    val+=w
                    minimal=[]
                    for e in sorted({c&L for c in g if not c&fixed and (c&L).bit_count()<=h},
                                    key=int.bit_count):
                        if all(z&e!=z for z in minimal):
                            minimal.append(e)
                            events[e]+=w
            den=lcm(*range(1,h+1)) if h else 1
            single=Counter()
            for e,w in events.items():
                if e.bit_count()==1:single[e.bit_length()-1]+=w
            def upper(E):
                c=Counter({x:w*den for x,w in single.items()})
                for e in E:
                    charge=events[e]*den//e.bit_count()
                    for x in elems(e):c[x]+=charge
                return sum(sorted(c.values(),reverse=True)[:h])//den
            big=sorted((e for e in events if e.bit_count()>1),
                       key=lambda e:(e.bit_count(),-events[e]))
            if upper(big)<=val:
                ct["charge leaves"]+=1
                memo[L]=True
                return True
            if upper([])>val or depth>=3:
                ct["uncertified leaves"]+=1
                memo[L]=False
                return False
            # Find a prefix of events that can all be left unbranched:
            # even if they fire, without any later event the score suffices.
            a,b=0,len(big)
            while b-a>1:
                m=(a+b)//2
                if upper(big[:m])<=val:a=m
                else:b=m
            ct["missing-trace branch nodes"]+=1
            ok=all(solve(L^e,depth+1) for e in big[a:])
            memo[L]=ok
            return ok
        return solve(L,0)
    def visit(F,P):
        clock()
        K=key(F)
        if K in seen:return
        seen.add(K)
        if len(F)+width(P)<lo:return
        ct["viable nodes"]+=1
        r=max(range(10),key=lambda j:(P&ranks[j]).bit_count())
        L=P&ranks[r]
        if len(F)+L.bit_count()>=lo:
            if all(x.bit_count()==r for x in F) and r in (4,5):ct["uniform"]+=1
            else:
                for n in range(lo,min(hi,len(F)+L.bit_count())+1):
                    ct["nonuniform size cases"]+=1
                    if not certify(F,L,n):
                        bad[n]+=1
                        ex.setdefault(n,(F,r,L.bit_count()))
        sig=[sum(((x>>j)&1)<<i for i,x in enumerate(F)) for j in range(7)]
        cc=[[j for j in range(7) if sig[j]==s] for s in set(sig)]
        ms=[sum(1<<j for j in c) for c in cc]
        pre=[{sum(1<<j for j in c[:i]) for i in range(len(c)+1)} for c in cc]
        for x in elems(P&~L):
            if all((x&m) in a for m,a in zip(ms,pre)):visit(F+(x,),P&nb[x])
    complete=True
    try:visit((),U)
    except TimeoutError:complete=False
    print("forbidden 00, window / complete / seconds", (lo,hi),complete,round(monotonic()-start,1),
          "width nodes",len(seen),"counts",dict(ct),"unresolved",dict(bad),"examples",ex,flush=True)
study(93,94,65)
study(90,92,190)
```
