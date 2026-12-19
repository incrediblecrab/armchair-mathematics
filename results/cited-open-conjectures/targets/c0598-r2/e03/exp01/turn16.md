```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# The previous 17 survivors are necessary for EVERY occurrence of the
# marked two-hole core, not just for the one used to label a SAT search.
# Re-anchor on every induced C6 in a partial graph, including new C6s
# made by a candidate fold witness. Iterate deletions from the catalog.
raw = [
(5,'cross',(18,18,36,18,36)), (5,'cross',(0,18,36,18,36)),
(6,'cross',(18,36,18,36,18,36)), (6,'cross',(0,18,36,0,18,36)),
(5,'bridge1',(9,31)), (5,'bridge1',(18,31)), (5,'cross',(0,18,0,18,18)),
(4,'cross',(18,18,36,38)), (5,'cross',(18,18,18,18,18)),
(4,'cross',(18,18,36,36)), (4,'cross',(0,18,18,36)),
(4,'cross',(0,54,0,54)), (4,'cross',(18,36,18,36)),
(4,'cross',(0,18,0,18)), (4,'cross',(0,18,36,18)),
(4,'cross',(0,18,0,36)), (4,'bridge1',(21,5))]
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
    return [a|(((t>>v)&1)<<n) for v,a in enumerate(A)]+[t|(1<<n)]

def graph(h,k,w):
    A=ring(6)+[a<<6 for a in ring(h)]
    if k=='bridge1':
        return attach(A,w[0]|(w[1]<<6))
    for j,t in enumerate(w,6):
        A[j]|=t
        for v in bits(t):
            A[v]|=1<<j
    return A

def actions(h,opp=False):
    return [tuple((a+s*i)%h for i in range(h))
            for a in ((0,3) if opp else range(h)) for s in (-1,1)]

@lru_cache(None)
def images(h,opp):
    return tuple(tuple(sum(1<<p[i] for i in bits(m)) for m in range(1<<h))
                 for p in actions(h,opp))

@lru_cache(None)
def canon(h,k,w):
    L=images(6,True)
    if k=='cross':
        return h,k,min(tuple(f[w[p[j]]] for j in range(h)) for f in L for p in actions(h))
    return h,k,(min(f[w[0]] for f in L),min(f[w[1]] for f in images(h,False)))

roots={canon(*r):graph(*r) for r in raw}
assert len(roots)==len(raw)

def holes(A):
    n=len(A)
    out=[]
    def extend(start,p,used,avail):
        last=p[-1]
        if len(p)>=3:
            # Close by a fresh common neighbor of the two ends which
            # sees none of the internal vertices.
            closing=A[last]&A[start]&~used&~((1<<(start+1))-1)
            for u in p[1:-1]:
                closing&=~A[u]
            for w in bits(closing):
                if p[1]<w:
                    out.append((p+(w,),used|(1<<w)))
        if len(p)<5:
            for w in bits(A[last]&avail):
                extend(start,p+(w,),used|(1<<w),avail&~A[last]&~(1<<w))
    for i in range(n):
        extend(i,(i,),1<<i,((1<<n)-1)&~((1<<(i+1))-1))
    return out

def projection(a,p):
    return sum(((a>>v)&1)<<i for i,v in enumerate(p))

def marked(A):
    hs=holes(A)
    inds=[]
    n=len(A)
    for c,mc in hs:
        if len(c)!=6:
            continue
        for b,mb in hs:
            if mc&mb:
                continue
            h=len(b)
            for off in range(3):
                if (A[c[off]]|A[c[off+3]])&mb:
                    continue
                p=c[off:]+c[:off]
                word=tuple(projection(A[u],p) for u in b)
                if any(word):
                    yield canon(h,'cross',word)
                    continue
                outside=((1<<n)-1) ^ (mc|mb)
                left=[]
                right=[]
                mid=0
                for u in bits(outside):
                    x,y=A[u]&mc,A[u]&mb
                    if x and y:
                        yield canon(h,'bridge1',(projection(x,p),projection(y,b)))
                    elif x:
                        left.append(u)
                    elif y:
                        right.append(u)
                    else:
                        mid|=1<<u
                for u in left:
                    for v in right:
                        if A[u]>>v&1:
                            yield canon(h,'bridge2',(projection(A[u],p),projection(A[v],b)))
                        elif A[u]&A[v]&mid:
                            yield canon(h,'bridge3',(projection(A[u],p),projection(A[v],b)))

# Check the path-based hole generator independently on every input root.
def slow_holes(A):
    res=set()
    for h in (4,5,6):
        for vs in combinations(range(len(A)),h):
            m=sum(1<<v for v in vs)
            if not all((A[v]&m).bit_count()==3 for v in vs):
                continue
            f=seen=1<<vs[0]
            while f:
                ns=0
                for v in bits(f):
                    ns|=A[v]
                f=ns&m&~seen
                seen|=f
            if seen==m:
                res.add(m)
    return res

for r,A in roots.items():
    fast=[m for p,m in holes(A)]
    assert len(fast)==len(set(fast)) and set(fast)==slow_holes(A)
    assert r in set(marked(A))

def static_closure(live):
    while True:
        bad={}
        for r in sorted(live):
            w=next((x for x in marked(roots[r]) if x not in live),None)
            if w is not None:
                bad[r]=w
        if not bad:
            return live
        print("re-anchoring alone, root -> forbidden contained root",list(bad.items()),flush=True)
        live=live-set(bad)

def possible(A,rawtypes):
    n=len(A)
    cap=[D+1-a.bit_count() for a in A]
    saturated=sum(1<<v for v,c in enumerate(cap) if c==0)
    almost=sum(1<<v for v,c in enumerate(cap) if c==1)
    folds=[(u,v) for u in range(n) for v in range(n) if u!=v and not A[u]&~(1<<u)&~A[v]]
    block=[0]*n
    for u,v in folds:
        if not cap[u]:
            return None
        block[u]|=1<<v
    opts=[t for t in rawtypes if t and t.bit_count()<=D and not t&saturated
          and not(t.bit_count()==D and any(not t&~a for a in A))
          and all(not (block[u]&t) and (A[u]&~(1<<u)&~t) for u in bits(t&almost))]
    if not opts:
        return None
    full=(1<<len(opts))-1
    W=[sum(1<<i for i,t in enumerate(opts) if t>>v&1) for v in range(n)]
    arms=[[] for _ in range(6)]
    endmask=[0]*6
    def walk(v,q,avail,closed,k):
        arms[k].append((closed,q))
        endmask[k]|=q
        if k<5:
            for w in bits(avail&A[v]):
                qq=q&~W[w]
                if qq:
                    walk(w,qq,avail&~A[v]&~(1<<w),closed|A[w],k+1)
    # Store vertex set as well as closed neighborhood for testing
    # anticompleteness between the two arms of a P6.
    def arm(v,q,m,avail,closed,k):
        arms[k].append((m,closed,q))
        endmask[k]|=q
        if k<5:
            for w in bits(avail&A[v]):
                qq=q&~W[w]
                if qq:
                    arm(w,qq,m|(1<<w),avail&~A[v]&~(1<<w),closed|A[w],k+1)
    for v in range(n):
        if W[v]:
            arm(v,W[v],1<<v,((1<<n)-1)^(1<<v),A[v],1)
    allowed=full&~endmask[5]
    for k in (1,2):
        for m,c,a in arms[k]:
            if a&allowed:
                bad=0
                for m2,c2,b in arms[5-k]:
                    if not c&m2:
                        bad|=b
                allowed&=~(bad&a)
    out=[]
    for i in bits(allowed):
        t=opts[i]
        ell=1+max(k for k in range(1,5) if endmask[k]>>i&1)
        slots=D-t.bit_count()
        w2=2+slots if ell==4 else 2+2*slots*sum((D-1)**j for j in range(5-ell))
        out.append((t,w2))
    return cap,folds,out

def price(A,cap,folds,opts):
    n=len(A)
    T=[t for t,w in opts]
    F=[[i for i,t in enumerate(T) if t>>u&1 and not t>>v&1] for u,v in folds]
    if not T or any(not f for f in F):
        return None
    M=np.zeros((len(T),n+len(F)),dtype=np.int32)
    for i,t in enumerate(T):
        for u in bits(t):
            M[i,u]=1
    for j,f in enumerate(F):
        M[f,n+j]=-1
    w=np.array([v for t,v in opts],dtype=np.int64)
    sol=linprog(cap+[-1]*len(F),A_ub=-M,b_ub=-w,
                bounds=[(0,None)]*n+[(0,96)]*len(F),method='highs')
    assert sol.success
    scale=100000
    p=np.maximum(0,np.rint(sol.x*scale).astype(np.int64))
    p[:n]+=max(0,int(np.max(w*scale-M@p)))
    assert np.all(M@p>=w*scale)
    upper=n+int(np.dot(cap,p[:n])-p[n:].sum())//(2*scale)
    return (upper,T,F) if upper>=TARGET else None

stats=Counter()
def info(A,allowed,live,end):
    dat=possible(A,allowed)
    if dat is None:
        return None
    cap,folds,opts=dat
    if price(A,cap,folds,opts) is None:
        stats['old bound or fold']+=1
        return None
    keep=[]
    for i,(t,w) in enumerate(opts):
        if monotonic()>end:
            # Untested types are retained; never turn a timeout into a cut.
            keep.extend(opts[i:])
            break
        if any(x not in live for x in marked(attach(A,t))):
            stats['forbidden one-vertex extensions']+=1
        else:
            keep.append((t,w))
    z=price(A,cap,folds,keep)
    if z is None:
        stats['bound or fold after re-anchoring']+=1
    return z

def rec(A,z,live,end,depth):
    if monotonic()>end:
        return 'limit'
    n=len(A)
    if n>=TARGET or not depth:
        return 'open'
    b,T,F=z
    order=min(F,key=len) if F else range(len(T))
    remaining=set(T)
    for i in order:
        if monotonic()>end:
            return 'limit'
        t=T[i]
        ls=sorted(remaining)
        candidates=ls+[1<<n]+[(1<<n)|u for u in ls if u.bit_count()<D]
        B=attach(A,t)
        zz=info(B,candidates,live,end)
        if zz is not None:
            result=rec(B,zz,live,end,depth-1)
            if result!='closed':
                return result
        remaining.remove(t)
    return 'closed'

start=monotonic()
live=static_closure(set(roots))
print('initial re-anchoring closure',len(live),'of',len(roots),flush=True)
for depth,seconds in [(0,2),(1,3),(3,6),(8,9)]:
    old=set(live)
    closed=set()
    status=Counter()
    for r in sorted(old):
        if monotonic()-start>242:
            status['not attempted']+=1
            continue
        A=roots[r]
        end=min(start+245,monotonic()+seconds)
        data=info(A,range(1,1<<len(A)),old,end)
        res='closed' if data is None else rec(A,data,old,end,depth)
        status[res]+=1
        if res=='closed':
            closed.add(r)
    live=static_closure(old-closed)
    print("depth",depth,"outcomes",dict(status),"new exclusions",sorted(old-live),
          "remaining",len(live),"elapsed",round(monotonic()-start,1),flush=True)
    if not live or monotonic()-start>242:
        break
print("unresolved degree-seven marked cores",sorted(live),"pruning",dict(stats),flush=True)
```
