```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time, math
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

start = time.monotonic()
stop = start + 238

def hasedge(s, F):
    while s:
        b = s & -s
        s ^= b
        if F[b.bit_length()-1] & s:
            return True
    return False

def templates(parents, n):
    k = n-1
    buckets, out = {}, []
    edges = list(combinations(range(n),2))
    for F in parents:
        for S in range(1<<k):
            deg = S.bit_count()
            if deg > 2*n//3 or any(F[i].bit_count()+((S>>i)&1)<deg for i in range(k)):
                continue
            if any(not hasedge(S&F[i],F) for i in range(k) if not (S>>i)&1):
                continue
            ins = [i for i in range(k) if (S>>i)&1]
            pairs = [(i,j) for i,j in combinations(ins,2) if (F[i]>>j)&1]
            ids = {e:1<<i for i,e in enumerate(pairs)}
            tris = [ids[i,j]|ids[i,l]|ids[j,l] for i,j,l in combinations(ins,3)
                    if (i,j) in ids and (i,l) in ids and (j,l) in ids]
            stack,seen = [0],set()
            while stack:
                cut = stack.pop()
                if cut in seen:
                    continue
                seen.add(cut)
                tri = next((t for t in tris if not t&cut),0)
                if tri:
                    while tri:
                        b = tri & -tri
                        tri ^= b
                        stack.append(cut|b)
                    continue
                if len({t&cut for t in tris if (t&cut).bit_count()==1})!=cut.bit_count():
                    continue
                R = [r|(((S>>i)&1)<<k) for i,r in enumerate(F)]+[S]
                for t,(i,j) in enumerate(pairs):
                    if (cut>>t)&1:
                        R[i]^=1<<j
                        R[j]^=1<<i
                ds = [r.bit_count() for r in R]
                if min(ds)<deg or any(not hasedge(R[i]&R[j],R)
                                      for i,j in edges if not (R[i]>>j)&1):
                    continue
                sig = tuple(sorted((ds[i],tuple(sorted(ds[j] for j in range(n)
                                                        if (R[i]>>j)&1)))
                                   for i in range(n)))
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from((i,j) for i,j in edges if (R[i]>>j)&1)
                bucket = buckets.setdefault(sig,[])
                if not any(nx.is_isomorphic(G,H) for H in bucket):
                    bucket.append(G)
                    out.append(tuple(R))
    return out

def compress(R):
    ids = list(dict.fromkeys(R))
    reps = [R.index(r) for r in ids]
    return tuple(sum(1<<j for j,i in enumerate(reps) if r&(1<<i)) for r in ids)

def gram(A,w):
    d=np.sqrt(w)
    lam,U=np.linalg.eigh(d[:,None]*A*d)
    neg=lam<0
    q=24
    T=np.rint(q*U[:,neg]*np.sqrt(-lam[neg])/d[:,None]).astype(np.int64)
    K=T@T.T
    return 4*q**4-9*(K*K+A*np.maximum(0,q**4+2*q*q*K))

def test(F, previous):
    k=len(F)
    full=(1<<k)-1
    bits=((np.arange(full+1)[:,None]>>np.arange(k))&1).astype(np.int64)
    A=np.array([[(r>>j)&1 for j in range(k)] for r in F],dtype=np.int64)
    ind=[s for s in range(full+1) if not hasedge(s,F)]
    two={a|b for i,a in enumerate(ind) for b in ind[i:]}
    three={a|b for a in two for b in ind}
    if full in three:
        return "3-colorable",{},None
    tris=[(1<<i)|(1<<j)|(1<<h) for i,j,h in combinations(range(k),3)
          if A[i,j] and A[i,h] and A[j,h]]
    if any(all(s&t for t in tris) for s in ind):
        # Split into an independent set and a triangle-free set. With part
        # masses x,y the determinant test is (2/9)*(x-y/2)^2 >= 0.
        return "independent + triangle-free",{},None

    cl=[s for s in range(1,full+1) if all(A[i,j] for i,j in
                                           combinations(np.flatnonzero(bits[s]),2))]
    assert max(map(int.bit_count,cl))==3
    Ms=[]
    for s in three:
        if all((s|(1<<i)) not in three for i in range(k) if not (s>>i)&1):
            Ms.append(4-9*A+3*A*bits[s,:,None]*bits[s])

    # Split into induced pieces. Frobenius PSD duality bounds sqrt(s+) by
    # lambda_max([[p,sqrt(e)],[sqrt(e),q]]) if p*q <= e; if e<p*q,
    # use sqrt(p*p+q*q+2*e) instead. To avoid the latter case entirely,
    # use max(sqrt(e),sqrt(p*q)) for the off-diagonal. This yields the
    # determinant test provided the target is also >= p+q, which holds here.
    ct=Counter()
    inds=set(ind)
    typ={}
    for s in range(1,full):
        if s in inds:
            typ[s]=0
        elif not any(t&s==t for t in tris):
            typ[s]=3
        elif (s.bit_count()<=previous or s in three or
              any(all(i&t for t in tris if t&s==t) for i in ind if i&s==i)):
            typ[s]=4
    for s in range(1,full//2+1):
        t=full^s
        if s in typ and t in typ:
            x=bits[s]
            g=4-typ[s]*x
            h=4-typ[t]*(1-x)
            M=g[:,None]*h+h[:,None]*g-36*A*(x[:,None]!=x)
            Ms.append(M)

    Ms.append(gram(A,np.ones(k)))
    for s in cl:
        if s.bit_count()>=2:
            Ms.append(gram(A,1+7*bits[s]))
    MM=np.array(Ms)
    dg=np.diagonal(MM,axis1=1,axis2=2)
    assert np.all((dg[:,:,None]+dg[:,None,:]-2*MM)[:,A==0]<=0)
    assert 4*k*k*int(np.max(np.abs(MM)))<2**62
    allm=(1<<len(Ms))-1
    rows={}
    def row(s):
        if s not in rows:
            a=((bits[s]@MM)@bits.T)>=0
            packed=np.packbits(a.T,axis=1,bitorder="little")
            rows[s]=[int.from_bytes(z.tobytes(),"little") for z in packed]
        return rows[s]

    # Specify the cells in order of increasing weight. Removing a minimum
    # leaves a nonnegative common layer plus a residual supported on S.
    # For any fixed M, transfers between nonadjacent residual cells have
    # nonpositive quadratic curvature. Holding all layer coefficients and
    # total residual fixed, a minimum is attained on a clique. In that
    # clique, sorting the residual gives rays which are nested subcliques.
    subcl=[[t for t in cl if t&s==t] for s in range(full+1)]
    intrinsic=[]
    for s in range(full+1):
        ok=allm
        for c in subcl[s]:
            r=row(c)
            for d in subcl[c]:
                ok &= r[d]
        intrinsic.append(ok)
    @lru_cache(maxsize=None)
    def between(p,s):
        r=row(p)
        ok=allm
        for c in subcl[s]:
            ok &= r[c]
        return ok

    first=None
    def visit(s,anc,valid):
        nonlocal first
        ct["nodes"]+=1
        good=valid&intrinsic[s]
        for p in anc:
            good &= between(p,s)
            if not good:
                break
        if good:
            ct["certified orders"]+=math.factorial(s.bit_count())
            return
        r=row(s)
        new=valid&r[s]
        for p in anc:
            new &= r[p]
        if not new or s.bit_count()<=1:
            ct["unresolved orders"]+=math.factorial(s.bit_count())
            if first is None:
                first=anc+(s,)
            return
        b=s
        while b:
            bit=b&-b
            b^=bit
            visit(s^bit,anc+(s,),new)
    visit(full,(),allm)
    assert ct["certified orders"]+ct["unresolved orders"]==math.factorial(k)
    return ("all weight orders" if first is None else "partial"),dict(ct),first

previous=5
parents=[(0,)]
for n in range(2,12):
    if time.monotonic()>stop-25:
        break
    parents=templates(parents,n)
    if n<6:
        continue
    tally=Counter()
    cache={}
    first=None
    not_run=0
    for R in parents:
        if time.monotonic()>=stop:
            not_run+=1
            continue
        F=compress(R)
        if F not in cache:
            cache[F]=test(F,previous)
        kind,ct,unresolved=cache[F]
        tally[kind]+=1
        if unresolved is not None and first is None:
            first=(F,unresolved)
    if not not_run and not tally["partial"] and previous==n-1:
        previous=n
    print("order",n,"maximal templates",len(parents),"counts",dict(tally),
          "untested",not_run,"all orders through",previous,
          "first unresolved (bit rows, nested supports)",first,flush=True)
    stats=Counter()
    for _,ct,_ in cache.values():
        stats.update(ct)
    print("raw order-cone counts (one per distinct labeled compressed tuple)",dict(stats),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
