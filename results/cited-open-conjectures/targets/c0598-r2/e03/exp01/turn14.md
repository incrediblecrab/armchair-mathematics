```python
from itertools import product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Refine each degree-six packing by actually adjoining a required fold
# witness. Re-root the BFS bound at the larger induced core, so mandatory
# first-layer edges now consume degree and can shorten the remaining depth.
D, TARGET = 6, 20

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def ring(h):
    return [(1<<i)|(1<<((i+1)%h))|(1<<((i-1)%h)) for i in range(h)]

def attach(A,t):
    n=len(A)
    return [a|(((t>>v)&1)<<n) for v,a in enumerate(A)]+[t|(1<<n)]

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
    A=ring(6)+[m<<6 for m in ring(h)]
    L,R=maps(6,True),actions(h)
    cols=[m for m in range(64) if not m&9 and not has6(attach(ring(6),m))]
    seen=set()
    for word in product(cols,repeat=h):
        if not any(word) or word in seen:
            continue
        if any(sum((t>>i)&1 for t in word)>D-2 for i in (1,2,4,5)):
            continue
        seen.update(tuple(f[word[p[j]]] for j in range(h)) for f in L for p in R)
        B=A[:]
        for j,t in enumerate(word,6):
            B[j]|=t
            for i in bits(t):
                B[i]|=1<<j
        if not has6(B):
            yield "cross",word,B
    R=maps(h)
    for k,t,u in product((1,2,3),[m for m in range(1,64) if m==min(f[m] for f in L)],
                         [m for m in range(1,1<<h) if m==min(f[m] for f in R)]):
        if k==1:
            if t.bit_count()+u.bit_count()>D:
                continue
            B=attach(A,t|(u<<6))
        else:
            if 1+max(t.bit_count(),u.bit_count())>D:
                continue
            B=attach(A,t)
            for i in range(1,k):
                B=attach(B,(1<<(len(B)-1))|((u<<6) if i==k-1 else 0))
        if not has6(B):
            yield "bridge"+str(k),(t,u),B

def admissible(A,raw):
    n=len(A)
    saturated=sum(1<<i for i,m in enumerate(A) if m.bit_count()==D+1)
    raw=[t for t in raw if t and not t&saturated and t.bit_count()<=D]
    if not raw:
        return [],[]
    full=(1<<len(raw))-1
    W=[sum(1<<j for j,t in enumerate(raw) if t>>v&1) for v in range(n)]
    P=[[] for _ in range(6)]
    def walk(v,start,m,avail,closed,k):
        P[k].append((start,m,closed))
        if k<5:
            for w in bits(avail&A[v]):
                walk(w,start,m|(1<<w),avail&~A[v]&~(1<<w),closed|A[w],k+1)
    for v in range(n):
        walk(v,v,1<<v,((1<<n)-1)^(1<<v),A[v],1)
    @lru_cache(None)
    def misses(m):
        a=full
        for v in bits(m):
            a&=~W[v]
        return a
    # In each old induced arm the new vertex sees only its near end.
    arm=[[] for _ in range(6)]
    endmask=[0]*6
    for k in range(1,6):
        for v,m,c in P[k]:
            a=W[v]&misses(m^(1<<v))
            if a:
                arm[k].append((m,c,a))
                endmask[k]|=a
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
    weights=[]
    for i in bits(allowed):
        t=raw[i]
        ell=1+max(k for k in range(1,5) if endmask[k]>>i&1)
        T.append(t)
        weights.append(1+(D-t.bit_count())*sum((D-1)**j for j in range(5-ell)))
    return T,weights

def dual(n,cap,F,T,w):
    if not T:
        return n
    M=np.zeros((len(T),n+len(F)),dtype=np.int32)
    for i,t in enumerate(T):
        for j in bits(t):
            M[i,j]=1
    for j,f in enumerate(F):
        M[f,n+j]=-1
    ans=linprog(cap+[-1]*len(F),A_ub=-M,b_ub=-np.array(w),
                bounds=[(0,None)]*n+[(0,64)]*len(F),method='highs')
    assert ans.success
    scale=1000000
    p=np.maximum(0,np.rint(ans.x*scale).astype(np.int64))
    W=np.array(w,dtype=np.int64)*scale
    p[:n]+=max(0,int(np.max(W-M@p)))
    assert np.all(M@p>=W)
    return n+int(np.dot(cap,p[:n])-p[n:].sum())//scale

stats=Counter()
def info(A,raw):
    n=len(A)
    cap=[D+1-a.bit_count() for a in A]
    assert min(cap)>=0
    folds=[(u,v) for u in range(n) for v in range(n) if u!=v
           and not A[u]&~(1<<u)&~A[v]]
    if any(not cap[u] for u,v in folds):
        stats['saturated fold']+=1
        return None
    T,w=admissible(A,raw)
    F=[]
    for u,v in folds:
        inds=[i for i,t in enumerate(T) if t>>u&1 and not(t>>v&1)]
        if not inds:
            stats['inseparable fold']+=1
            return None
        F.append(inds)
    bound=dual(n,cap,F,T,w)
    if bound<TARGET:
        stats['certified order below 20']+=1
        return None
    return T,w,F,bound

def descend(A,data,deadline,depth,maxdepth,counter):
    if monotonic()>deadline:
        return 'limit',None
    n=len(A)
    T,w,F,b=data
    counter[depth]+=1
    if n>=TARGET or depth>=maxdepth:
        return 'open',(n,b,depth)
    # A fold requires at least one type in its witness set. If there
    # is no core fold, connectedness still requires a first-layer type.
    inds=min(F,key=len) if F else list(range(len(T)))
    inds=sorted(inds,key=lambda j:(-w[j],T[j].bit_count(),T[j]))
    remaining=set(T)
    for i in inds:
        if monotonic()>deadline:
            return 'limit',None
        t=T[i]
        B=attach(A,t)
        # Split by the first chosen type in inds. Earlier witness types
        # are absent, while a second copy of this very type is allowed.
        live=sorted(remaining)
        raw=live+[1<<n]+[(1<<n)|u for u in live if u.bit_count()<D]
        child=info(B,raw)
        if child is not None:
            res,detail=descend(B,child,deadline,depth+1,maxdepth,counter)
            if res!='closed':
                return res,detail
        remaining.remove(t)
    return 'closed',None

start=monotonic()
todo=[]
for h in (4,5,6):
    before=sum(stats.values())
    nr=0
    for kind,word,A in roots(h):
        nr+=1
        data=info(A,range(1,1<<len(A)))
        if data is not None:
            todo.append((h,kind,word,A,data))
    print("raw cores",h,nr,"root exclusions",sum(stats.values())-before,flush=True)
print("remaining before actual witness augmentation",len(todo),flush=True)

# Iterative deepening: a depth cutoff is only unresolved, never an
# exclusion. Give every root a chance before revisiting difficult ones.
for depth,budget in [(1,1.3),(2,2.0),(4,3.0),(8,5.0)]:
    nxt=[]
    outcomes=Counter()
    counts=Counter()
    for h,kind,word,A,data in sorted(todo,key=lambda item:item[4][-1]):
        if monotonic()-start>235:
            nxt.append((h,kind,word,A,data))
            outcomes['not attempted']+=1
            continue
        res,detail=descend(A,data,min(start+240,monotonic()+budget),0,depth,counts)
        outcomes[res]+=1
        if res!='closed':
            nxt.append((h,kind,word,A,data))
    todo=nxt
    print("actual witnesses depth",depth,"root outcomes",dict(outcomes),
          "visited viable cores by depth",dict(sorted(counts.items())),
          "remaining by missed hole",dict(Counter(x[0] for x in todo)),
          "elapsed",round(monotonic()-start,1),flush=True)
    if not todo or monotonic()-start>235:
        break
print("unexcluded roots (missed hole,kind,masks,original certified upper)",
      [(h,k,w,d[-1]) for h,k,w,A,d in todo],
      "all local rejections",dict(stats),flush=True)
```
