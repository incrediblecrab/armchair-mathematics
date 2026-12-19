```python
from itertools import product, combinations
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import numpy as np

# Test the nine layouts not fully reduced on turn 6. Compare replacements
# against an arbitrary PARTNER contribution at all six vertices jointly,
# not just its chords. No cuts, duplicate edges, or assumptions about
# proper path words are needed for a successful replacement.
path = {(i,i+1) for i in range(5)}
cells = ((0,1,2,6),(2,3,7),(3,4,5,7),(5,6,7),
         (2,6,7),(5,6,9),(5,9,10),(0,6,11))
W = [w for w in product(range(4),repeat=6)
     if tuple(dict.fromkeys(w)) == tuple(range(len(set(w))))]
pc = np.array([i.bit_count() for i in range(16)],np.uint8)
sh = np.arange(6,dtype=np.uint32)*4

def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in combinations(f,2)}

def frame(a,b):
    fs = []
    for i,f in enumerate(cells):
        if len(f)==3:
            fs.append(f)
            continue
        mode = a if i==0 else b
        if mode=='C':
            fs.extend((u,v,12 if i==0 else 14) for u,v in zip(f,f[1:]+f[:1]))
        else:
            k=int(mode)
            u,v,x,y=f[k:]+f[:k]
            fs.extend(((u,v,x),(u,x,y)))
    return fs

def compact(fs):
    V=sorted(set().union(*map(set,fs)))
    assert V[:6]==list(range(6))
    return tuple(sorted(tuple(sorted(V.index(u) for u in f)) for f in fs))

def neighborhoods(fs):
    E=edges(fs)
    return [tuple(sorted(b if v==a else a for a,b in E if v in (a,b)))
            for v in range(1+max(max(f) for f in fs))]

@lru_cache(None)
def colors(n):
    x=np.arange(4**(n-6),dtype=np.uint32)
    return np.array([1<<np.array(w,np.uint8)[:,None] | np.zeros(len(x),np.uint8)
                     for w in W]), [(1<<((x>>(2*j))&3).astype(np.uint8))
                                    for j in range(n-6)]

@lru_cache(None)
def contexts(w):
    opts=[]
    for i in range(6):
        base=(1<<w[i-1] if i else 0)|(1<<w[i+1] if i<5 else 0)
        opts.append([base]+[x for x in range(1,16) if x!=base and
                            x&base==base and x.bit_count()==2]+[15])
    return np.array(list(product(*opts)),np.uint8),tuple(map(len,opts))

def worst_contexts(fs,guard):
    N=neighborhoods(fs)
    n=len(N)
    P,O=colors(n)
    touched=set().union(*(set(f) for f in guard))
    badw=[]
    badctx=[]
    supported=0
    for h,w in enumerate(W):
        C=[*P[h],*O]
        nb=[reduce(or_,(C[u] for u in s)) for s in N]
        ok=np.ones(len(C[0]),bool)
        for f in guard:
            ok &= pc[reduce(or_,(C[u] for u in f))]==3
        for v in range(6,n):
            if v not in touched:
                ok &= pc[nb[v]]>=min(3,len(N[v]))
        ctx,shape=contexts(w)
        valid=np.zeros(len(ctx),bool)
        if ok.any():
            supported+=1
            q=np.stack([np.full(ok.sum(),15,np.uint8) if v in touched else
                        np.where(pc[nb[v][ok]]>=3,15,nb[v][ok]) for v in range(6)],axis=1)
            x=np.unique((q.astype(np.uint32)<<sh).sum(axis=1,dtype=np.uint32))
            while len(x):
                m=x[-1]
                vec=((m>>sh)&15).astype(np.uint8)
                valid |= (pc[ctx|vec]>=3).all(axis=1)
                if valid.all():
                    break
                x=x[(x&m)!=x]
        # Any context with >=3 colors at a vertex is equivalent to 15.
        # Keep maximal losing contexts only; feasibility is increasing.
        win=valid.reshape(shape)
        lose=~win
        for i,k in enumerate(shape):
            d=np.moveaxis(lose,i,0)
            s=np.moveaxis(win,i,0)
            if k==2:
                d[0] &= s[1]
            else:
                assert k==5
                d[0] &= s[1:4].all(axis=0)
                d[1:4] &= s[4]
        take=ctx[lose.ravel()]
        badw.extend([h]*len(take))
        badctx.extend(take)
    return np.array(badw),np.array(badctx,np.uint8),supported

@lru_cache(None)
def triang(r):
    if len(r)<3:
        return ((),)
    return tuple(a+b+((r[0],r[j],r[-1]),) for j in range(1,len(r)-1)
                 for a in triang(r[:j+1]) for b in triang(r[j:]))

def catalogue():
    out=set()
    for p in (6,7,8):
        r=tuple(range(p))
        out.update(map(compact,triang(r)))
        if p==8:
            continue
        for k in range(3,p+1):
            for ring in combinations(r,k):
                pairs=tuple(zip(ring,ring[1:]+ring[:1]))
                fan=tuple((a,b,p) for a,b in pairs)
                for pieces in product(*(triang(tuple((a+i)%p for i in range((b-a)%p+1)))
                                        for a,b in pairs)):
                    out.add(compact(fan+sum(pieces,())))
    for a,b in product('C01',repeat=2):
        for drop in ((9,10,11),(10,11),(9,10),(11,),(10,)):
            f=compact([t for t in frame(a,b) if not set(t)&set(drop)])
            if max(map(max,f))<9:
                out.add(f)
    return sorted(out,key=lambda f:(1+max(map(max,f)),len(f),f))

@lru_cache(None)
def space(t):
    m=1<<t
    one=(1<<m)-1
    sub=[1]
    for i in range(t):
        sub += [s | (s<<(1<<i)) for s in sub]
    has=[sum(1<<j for j in range(m) if j>>i&1) for i in range(t)]
    return one,sub,has

patterns=set()
for fs in triang(tuple(range(6))):
    ds=sorted(edges(fs)-path)
    patterns.update(frozenset(s) for k in range(len(ds)+1) for s in combinations(ds,k))
cores=catalogue()
print("Candidate replacement cores:",len(cores),"by order:",
      sorted(Counter(1+max(map(max,f)) for f in cores).items()),flush=True)
assert len(patterns)==90

def reductions(key):
    a,b,g=key
    raw=frame(a,b)
    V=sorted(set().union(*map(set,raw)))
    target=compact(raw)
    guard=tuple(tuple(V.index(v) for v in cells[i]) for i in g)
    E=edges(target)
    budget=len(V)-6+len(guard)
    wi,ctx,sup=worst_contexts(target,guard)
    ds=[d for d in patterns if not d&E]
    covered=set()
    uniform=None
    ntypes=0

    @lru_cache(None)
    def col(n,v):
        P,O=colors(n)
        if v<6:
            return P[:,v,:]
        return np.broadcast_to(O[v-6],(len(W),len(O[v-6])))

    @lru_cache(None)
    def rain(n,f):
        return (pc[reduce(or_,(col(n,v) for v in f))]==3).astype(np.uint16)

    @lru_cache(None)
    def fail(n,v,N):
        m=reduce(or_,(col(n,u) for u in N))[wi]
        if v<6:
            m=m|ctx[:,v,None]
        return (pc[m] < (3 if v<6 else min(3,len(N)))).astype(np.uint16)

    for fs in cores:
        N=neighborhoods(fs)
        n,t=len(N),len(fs)
        if n-6>=budget:
            continue
        ch=frozenset(e for e in edges(fs)-path if e[1]<6)
        applicable={d for d in ds if not ch&d}
        if not applicable:
            continue
        one,sub,has=space(t)
        allowed=sum(1<<m for m in range(1<<t) if n-6+m.bit_count()<budget)
        R=reduce(or_,(rain(n,f)<<i for i,f in enumerate(fs)))[wi]
        D=reduce(or_,(fail(n,v,nb)<<v for v,nb in enumerate(N)))
        repair=[one]
        for v in range(n):
            hit=reduce(or_,(has[i] for i,f in enumerate(fs) if v in f),0)
            repair += [s&hit for s in repair]
        # For this assignment, exactly the guard specifications contained
        # in R and incident to every vertex in D satisfy the proxy. Such
        # a specification cannot dominate on this target-losing context.
        for pair in np.unique((R.astype(np.uint32)<<n)|D):
            h=int(pair)
            allowed &= ~(sub[h>>n] & repair[h&((1<<n)-1)])
            if not allowed:
                break
        if allowed:
            ntypes+=allowed.bit_count()
            covered.update(applicable)
            if len(applicable)==len(ds):
                ids=[i for i in range(1<<t) if allowed>>i&1]
                m=min(ids,key=lambda i:(i.bit_count(),i))
                entry=(n-6+m.bit_count(),fs,m)
                if uniform is None or entry<uniform:
                    uniform=entry
    for func in (col,rain,fail):
        func.cache_clear()
    return len(ds),len(covered),ntypes,sup,len(wi),uniform

tot=Counter()
for a,g in product('C01',((4,7),(5,6),())):
    key=(a,'1',g)
    adm,cov,n,s,q,u=reductions(key)
    print(key,"patterns certified / admissible",cov,adm,
          "dominating marked cores",n,"supported words",s,
          "maximal losing word/contexts",q,"cheapest uniform proxy",u,flush=True)
    tot.update(patterns=adm,certified=cov,uniform=int(u is not None))
print("Totals, counting only directly glued simple replacement comparisons:",dict(tot))
```
