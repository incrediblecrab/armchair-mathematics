```python
from itertools import combinations, combinations_with_replacement, product, islice
from functools import lru_cache
from collections import Counter
import numpy as np

def engine(b, cycle):
    edges = [(i, i+1) for i in range(b-1)]
    if cycle:
        edges.append((b-1, 0))
    nb = [0]*b
    for u,v in edges:
        nb[u] |= 1 << v
        nb[v] |= 1 << u
    full = (1 << b)-1
    profiles = [set() for _ in range(1+len(edges))]
    profiles[0].add((full, 0, ()))

    # A consists of the occupied bags incident to a retained edge BEFORE repair.
    # After repair at most four vertices are nonisolated. Before repair there
    # can be at most two more, namely the two distinguished endpoints.
    for z in range(2, min(b,6)+1):
        for A in combinations(range(b), z):
            mask = sum(1 << i for i in A)
            if any(not (nb[i] & mask) for i in A):
                continue
            rem = full ^ mask
            for i in A:
                rem &= ~nb[i]
            pairs = [(j, A.index(u), A.index(v)) for j,(u,v) in enumerate(edges)
                     if (mask >> u) & (mask >> v) & 1]
            for t in range(z,7):
                for extra in combinations_with_replacement(range(z),t-z):
                    q = [1]*z
                    for i in extra:
                        q[i] += 1
                    req = tuple((A[i],q[i]) for i in range(z) if q[i]>1)
                    d = [0]*z
                    ec = 0
                    for _,i,j in pairs:
                        ec += q[i]*q[j]
                        d[i] += q[j]
                        d[j] += q[i]
                    if ec > 4:
                        continue
                    # For a graph on at most four nonisolated vertices,
                    # max degree <= 2 and <= 3 edges suffice except for K3.
                    if t<=4 and ec<=3 and max(d)<=2 and (t,ec)!=(3,3):
                        profiles[0].add((rem,t,req))
                    for eid,i,j in pairs:
                        non = t - int(d[i]==1) - int(d[j]==1)
                        if non>4 or (non,ec-1)==(3,3):
                            continue
                        if any(d[l] - int(l in (i,j) and q[l]==1)>2
                               for l in range(z)):
                            continue
                        profiles[1+eid].add((rem,t,req))

    def evaluator(W):
        @lru_cache(None)
        def alpha(mask):
            if not mask:
                return np.zeros(len(W),dtype=np.int16)
            bit = mask & -mask
            i = bit.bit_length()-1
            return np.maximum(alpha(mask ^ bit),
                              W[:,i] + alpha(mask & ~(bit | nb[i])))

        @lru_cache(None)
        def penalty(req):
            if not req:
                return 0
            ok = np.ones(len(W),dtype=bool)
            for i,q in req:
                ok &= W[:,i]>=q
            return np.where(ok,0,-1000).astype(np.int16)

        def score(j):
            out = np.full(len(W),-1000,dtype=np.int16)
            for rem,t,req in profiles[j]:
                np.maximum(out,alpha(rem)+t+penalty(req),out=out)
            return out
        return alpha,score

    return edges,nb,full,evaluator

def necklaces(b, alphabet):
    a = [0]*(b+1)
    def visit(t,p):
        if t>b:
            if b%p==0:
                w = tuple(1+x for x in a[1:])
                rev = w[::-1]
                if all(w <= rev[i:]+rev[:i] for i in range(b)):
                    yield w
            return
        a[t] = a[t-p]
        yield from visit(t+1,p)
        for j in range(a[t-p]+1,alphabet):
            a[t] = j
            yield from visit(t+1,t)
    yield from visit(1,1)

def weights(b,cycle):
    alphabet = 3 if b <= (12 if cycle else 11) else 2
    if cycle:
        yield from necklaces(b,alphabet)
    else:
        for w in product(range(1,alphabet+1),repeat=b):
            if w<=w[::-1]:
                yield w
    if alphabet==2:
        # In addition to every binary weighting, allow up to three changed
        # sites of weights 2 or 3, at least one of which has weight 3.
        for k in (1,2,3):
            for ix in combinations(range(b),k):
                for vals in product((2,3),repeat=k):
                    if 3 not in vals:
                        continue
                    v = [1]*b
                    for i,x in zip(ix,vals):
                        v[i]=x
                    w = tuple(v)
                    if w>w[::-1]:
                        continue
                    if cycle and any(w>u[i:]+u[:i] for u in (w,w[::-1])
                                     for i in range(b)):
                        continue
                    yield w

def brute_h(w, edges, repair=None):
    bag = [i for i,x in enumerate(w) for _ in range(x)]
    ed = {frozenset(e) for e in edges}
    E = [(u,v) for u,v in combinations(range(len(bag)),2)
         if frozenset((bag[u],bag[v])) in ed]
    if repair is not None:
        i,j = edges[repair]
        E.remove(tuple(sorted((bag.index(i),bag.index(j)))))
    N = [0]*len(bag)
    for u,v in E:
        N[u] |= 1<<v
        N[v] |= 1<<u
    best = 0
    for mask in range(1<<len(bag)):
        sz = mask.bit_count()
        if sz<=best:
            continue
        d = [(N[i]&mask).bit_count() for i in range(len(bag)) if mask>>i&1]
        non,ds = sum(x>0 for x in d),sum(d)
        if non<=4 and max(d,default=0)<=2 and ds<=6 and (non,ds)!=(3,6):
            best=sz
    return best

def run(b,cycle):
    edges,nb,full,evaluator = engine(b,cycle)
    name = ('C' if cycle else 'P')+str(b)
    if name=='C12':
        for w in [(1,)*12,(2,)+(1,)*11,(2,2)+(1,)*10]:
            W=np.array([w],dtype=np.int16)
            _,score=evaluator(W)
            h=int(score(0)[0])
            he=[max(h,int(score(j+1)[0])) for j in range(len(edges))]
            assert h==brute_h(w,edges)
            assert all(x==brute_h(w,edges,j) for j,x in enumerate(he))
            print('seed check:',w,'h',h,'deletion h',he,flush=True)

    # Fields: tested, in-domain, strictly dense enough, saturated, both.
    counts=np.zeros(5,dtype=np.int64)
    best=None
    it=weights(b,cycle)
    while batch:=list(islice(it,2048)):
        W=np.array(batch,dtype=np.int16)
        alpha,score=evaluator(W)
        h=score(0)
        n=W.sum(axis=1)
        s=h-3
        m=n-s
        ef=sum(W[:,u]*W[:,v] for u,v in edges)
        gap=ef-(m*(m-1)//2-(m+3*(m%2))//2)
        domain=(s>=4)&(m>=4)
        counts[:3]+=[len(W),domain.sum(),(domain&(gap>0)).sum()]
        ok=domain.copy()
        # A repaired copy contains a clique of order s+2 through the two
        # repaired endpoints. Its other s vertices must use bags outside
        # their closed neighborhoods, giving this exact rejection test.
        for u,v in edges:
            rem=full & ~(nb[u]|nb[v]|(1<<u)|(1<<v))
            ok &= alpha(rem)>=s
        if not ok.any():
            continue
        ix=np.flatnonzero(ok)
        small=W[ix]
        _,repairscore=evaluator(small)
        good=np.ones(len(ix),dtype=bool)
        for j in range(len(edges)):
            good &= repairscore(j+1)==h[ix]+1
            if not good.any():
                break
        for i in ix[good]:
            counts[3]+=1
            counts[4]+=int(gap[i]>0)
            rec=(int(gap[i]),batch[i],int(h[i]),int(n[i]),int(s[i]),int(ef[i]))
            if best is None or rec>best:
                best=rec
            if gap[i]>0:
                print('COUNTEREXAMPLE',name,'(gap,w,h,n,s,|E(F)|)',rec,flush=True)
                return True
    print(name,'tested/domain/dense/saturated/both',counts.tolist(),
          'best (gap,w,h,n,s,|E(F)|)',best,flush=True)
    return False

order=[(12,True)]+[(b,c) for b in range(3,17) for c in (True,False)
                    if (b,c)!=(12,True)]
for b,c in order:
    if run(b,c):
        break
```
