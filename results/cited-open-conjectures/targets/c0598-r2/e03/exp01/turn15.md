```python
from itertools import product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# At maximum degree 7 a counterexample needs at least 21 vertices.
# Improve the BFS order bound using the no-fold condition on vertices
# in the SECOND layer, not just on vertices of the anchored core.
D, TARGET = 7, 21

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def ring(h):
    return [(1<<i)|(1<<((i+1)%h))|(1<<((i-1)%h)) for i in range(h)]

def attach(A,t):
    n=len(A)
    return [a|(((t>>i)&1)<<n) for i,a in enumerate(A)]+[t|(1<<n)]

def has6(A):
    def dfs(v,k,m):
        return k==6 or any(dfs(w,k+1,m&~A[v]&~(1<<w)) for w in bits(m&A[v]))
    full=(1<<len(A))-1
    return any(dfs(v,1,full^(1<<v)) for v in range(len(A)))

def actions(h,opp=False):
    return [tuple((a+s*i)%h for i in range(h))
            for a in ((0,3) if opp else range(h)) for s in (-1,1)]

def maps(h,opp=False):
    return [[sum(1<<p[v] for v in bits(m)) for m in range(1<<h)]
            for p in actions(h,opp)]

def roots(h):
    base=ring(6)+[m<<6 for m in ring(h)]
    L,R=maps(6,True),actions(h)
    cols=[m for m in range(64) if not m&9 and not has6(attach(ring(6),m))]
    seen=set()
    for word in product(cols,repeat=h):
        if not any(word) or word in seen:
            continue
        if any(sum((t>>i)&1 for t in word)>D-2 for i in (1,2,4,5)):
            continue
        seen.update(tuple(f[word[p[j]]] for j in range(h)) for f in L for p in R)
        A=base[:]
        for j,t in enumerate(word,6):
            A[j]|=t
            for i in bits(t):
                A[i]|=1<<j
        if not has6(A):
            yield "cross",word,A
    R=maps(h)
    for k,t,u in product((1,2,3),[m for m in range(1,64) if m==min(f[m] for f in L)],
                         [m for m in range(1,1<<h) if m==min(f[m] for f in R)]):
        if k==1:
            if t.bit_count()+u.bit_count()>D:
                continue
            A=attach(base,t|(u<<6))
        else:
            if 1+max(t.bit_count(),u.bit_count())>D:
                continue
            A=attach(base,t)
            for i in range(1,k):
                A=attach(A,(1<<(len(A)-1))|((u<<6) if i==k-1 else 0))
        if not has6(A):
            yield "bridge"+str(k),(t,u),A

def types(A,raw,cap,fold):
    n=len(A)
    sat=sum(1<<i for i in range(n) if cap[i]==0)
    almost=sum(1<<i for i in range(n) if cap[i]==1)
    openN=[a^(1<<u) for u,a in enumerate(A)]
    forbid=[0]*n
    for u,v in fold:
        forbid[u]|=1<<v
    opts=[]
    for t in raw:
        if not t or t&sat or t.bit_count()>D:
            continue
        if t.bit_count()==D and any(not(t&~a) for a in A):
            continue
        if any((forbid[u]&t) or not(openN[u]&~t) for u in bits(t&almost)):
            continue
        opts.append(t)
    if not opts:
        return [],[]
    full=(1<<len(opts))-1
    W=[sum(1<<i for i,t in enumerate(opts) if t>>v&1) for v in range(n)]
    arm=[[] for _ in range(6)]
    endmask=[0]*6
    @lru_cache(None)
    def misses(m):
        q=full
        for v in bits(m):
            q&=~W[v]
        return q
    def walk(v,first,m,available,closed,k):
        q=W[first]&misses(m^(1<<first))
        if not q:
            return
        arm[k].append((m,closed,q))
        endmask[k]|=q
        if k<5:
            for w in bits(A[v]&available):
                walk(w,first,m|(1<<w),available&~A[v]&~(1<<w),closed|A[w],k+1)
    for v in range(n):
        walk(v,v,1<<v,((1<<n)-1)^(1<<v),A[v],1)
    allowed=full&~endmask[5]
    for k in (1,2):
        for m,c,a in arm[k]:
            if a&allowed:
                bad=0
                for m2,c2,b in arm[5-k]:
                    if not c&m2:
                        bad|=b
                allowed&=~(a&bad)
    T=[]
    w2=[]
    for i in bits(allowed):
        t=opts[i]
        ell=1+max(k for k in range(1,5) if endmask[k]>>i&1)
        slots=D-t.bit_count()
        if ell==4:
            # Let y at distance 2 have neighbor x of type t. If z is
            # a neighbor of y missing N[x], it must be in layer 1:
            # otherwise the induced P4 ending at x extends by y,z.
            # Such z exists by fold-freeness. No descendant of y can
            # be at distance 3. Charge y fully to a short-arm neighbor
            # if any; otherwise split its charge over >=2 length-4
            # parents. A length-5 parent is impossible.
            w=2+slots
        else:
            w=2+2*slots*sum((D-1)**j for j in range(5-ell))
        T.append(t)
        w2.append(w)
    return T,w2

def dual(n,cap,F,T,w):
    if not T:
        return n
    M=np.zeros((len(T),n+len(F)),dtype=np.int32)
    for i,t in enumerate(T):
        for v in bits(t):
            M[i,v]=1
    for j,f in enumerate(F):
        M[f,n+j]=-1
    ans=linprog(cap+[-1]*len(F),A_ub=-M,b_ub=-np.array(w),
                bounds=[(0,None)]*n+[(0,96)]*len(F),method="highs")
    assert ans.success,ans.message
    scale=100000
    p=np.maximum(0,np.rint(ans.x*scale).astype(np.int64))
    W=np.array(w,dtype=np.int64)*scale
    p[:n]+=max(0,int(np.max(W-M@p)))
    assert np.all(M@p>=W)
    return n+int(np.dot(cap,p[:n])-p[n:].sum())//(2*scale)

pruned=Counter()
def info(A,raw):
    n=len(A)
    cap=[D+1-a.bit_count() for a in A]
    assert min(cap)>=0
    fold=[(u,v) for u in range(n) for v in range(n)
          if u!=v and not(A[u]&~(1<<u)&~A[v])]
    if any(not cap[u] for u,v in fold):
        pruned['saturated fold']+=1
        return None
    T,w=types(A,raw,cap,fold)
    F=[]
    for u,v in fold:
        f=[j for j,t in enumerate(T) if t>>u&1 and not(t>>v&1)]
        if not f:
            pruned['inseparable fold']+=1
            return None
        F.append(f)
    b=dual(n,cap,F,T,w)
    if b<TARGET:
        pruned['exact dual ceiling below 21']+=1
        return None
    return T,w,F,b

def visit(A,data,end,depth):
    if monotonic()>end:
        return 'limit'
    n=len(A)
    T,w,F,b=data
    if n>=TARGET or not depth:
        return 'open'
    inds=min(F,key=len) if F else range(len(T))
    inds=sorted(inds,key=lambda j:(-w[j],T[j].bit_count(),T[j]))
    remaining=set(T)
    for i in inds:
        if monotonic()>end:
            return 'limit'
        t=T[i]
        live=sorted(remaining)
        raw=live+[1<<n]+[(1<<n)|u for u in live if u.bit_count()<D]
        B=attach(A,t)
        child=info(B,raw)
        if child is not None:
            res=visit(B,child,end,depth-1)
            if res!='closed':
                return res
        remaining.remove(t)
    return 'closed'

start=monotonic()
todo=[]
for h in (4,5,6):
    nr=0
    ub=Counter()
    for kind,word,A in roots(h):
        nr+=1
        data=info(A,range(1,1<<len(A)))
        if data is not None:
            ub[data[-1]]+=1
            todo.append((h,kind,word,A,data))
    print("degree 7 missed hole",h,"all connected cores",nr,"root survivors",sum(ub.values()),
          "rigorous order ceilings",dict(sorted(ub.items())),"elapsed",round(monotonic()-start,1),flush=True)

for depth,seconds in [(1,.5),(2,.8),(4,1.3),(7,2.0),(12,4.0)]:
    nxt=[]
    outcomes=Counter()
    for item in sorted(todo,key=lambda x:x[4][-1]):
        h,kind,word,A,data=item
        if monotonic()-start>242:
            nxt.append(item)
            outcomes['not attempted']+=1
            continue
        res=visit(A,data,min(start+245,monotonic()+seconds),depth)
        outcomes[res]+=1
        if res!='closed':
            nxt.append(item)
    todo=nxt
    print("witness depth",depth,"outcomes",dict(outcomes),"remaining by hole",
          dict(Counter(x[0] for x in todo)),"elapsed",round(monotonic()-start,1),flush=True)
    if not todo or monotonic()-start>242:
        break
print("unresolved by ceiling",dict(sorted(Counter(x[4][-1] for x in todo).items())),
      "local rejections",dict(pruned),flush=True)
if len(todo)<=90:
    print("unresolved (hole,kind,masks,upper)",
          [(h,k,w,d[-1]) for h,k,w,A,d in todo],flush=True)
```
