```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import time, math
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import networkx as nx
import numpy as np

start = time.monotonic()
stop = start + 238

def hasedge(mask, F):
    while mask:
        b = mask & -mask
        mask ^= b
        if F[b.bit_length()-1] & mask:
            return True
    return False

def maximal(F):
    return all((F[i]>>j)&1 or hasedge(F[i]&F[j],F)
               for i,j in combinations(range(len(F)),2))

def extend(family):
    k = len(family[0])
    buckets, out = defaultdict(list), []
    for F in family:
        for S in range(1<<k):
            deg = S.bit_count()
            if deg > 2*(k+1)//3 or any(F[i].bit_count()+((S>>i)&1)<deg for i in range(k)):
                continue
            if any(not hasedge(F[i]&S,F) for i in range(k) if not (S>>i)&1):
                continue
            inside = [i for i in range(k) if (S>>i)&1]
            pairs = [(i,j) for i,j in combinations(inside,2) if (F[i]>>j)&1]
            ids = {e:1<<t for t,e in enumerate(pairs)}
            tri = [ids[i,j]|ids[j,l]|ids[i,l] for i,j,l in combinations(inside,3)
                   if (i,j) in ids and (j,l) in ids and (i,l) in ids]
            stack, visited = [0], set()
            while stack:
                cut = stack.pop()
                if cut in visited:
                    continue
                visited.add(cut)
                v = next((t for t in tri if not t&cut),0)
                if v:
                    while v:
                        b = v & -v
                        v ^= b
                        stack.append(cut|b)
                    continue
                if len({t&cut for t in tri if (t&cut).bit_count()==1})!=cut.bit_count():
                    continue
                R = [r|(((S>>i)&1)<<k) for i,r in enumerate(F)] + [S]
                for t,(i,j) in enumerate(pairs):
                    if (cut>>t)&1:
                        R[i]^=1<<j
                        R[j]^=1<<i
                ds = [r.bit_count() for r in R]
                if min(ds)<deg or not maximal(R):
                    continue
                sig = tuple(sorted((ds[i],tuple(sorted(ds[j] for j in range(k+1)
                                                       if (r>>j)&1))) for i,r in enumerate(R)))
                G = nx.Graph()
                G.add_nodes_from(range(k+1))
                G.add_edges_from((i,j) for i,j in combinations(range(k+1),2) if (R[i]>>j)&1)
                if not any(nx.is_isomorphic(G,H) for H in buckets[sig]):
                    buckets[sig].append(G)
                    out.append(tuple(R))
    return out

def compress(R):
    rows = list(dict.fromkeys(R))
    return tuple(sum(1<<j for j,s in enumerate(rows) if (r>>R.index(s))&1) for r in rows)

def positive_solution(M):
    # Test M y = -1 for a strictly positive solution when M is nonsingular.
    # A singular matrix need not be tested once proper faces are copositive:
    # at a negative interior minimum on sum x=1, every null vector sums to
    # zero, so it would give a direction to a boundary minimum of equal value.
    d = len(M)
    U = [list(row)+[-1] for row in M]
    prev = 1
    for i in range(d-1):
        h = next((j for j in range(i,d) if U[j][i]),None)
        if h is None:
            return False
        U[i],U[h] = U[h],U[i]
        a = U[i][i]
        for j in range(i+1,d):
            b = U[j][i]
            for t in range(i+1,d+1):
                U[j][t] = (a*U[j][t]-b*U[i][t])//prev
        prev = a
    den = abs(U[-1][d-1])
    if not den:
        return False
    y = [0]*d
    for i in reversed(range(d)):
        v = den*U[i][-1]-sum(U[i][j]*y[j] for j in range(i+1,d))
        assert v%U[i][i]==0
        y[i] = v//U[i][i]
        if y[i]<=0:
            return False
    return True

def check(F, previously, limit):
    k=len(F)
    full=(1<<k)-1
    B=((np.arange(full+1)[:,None]>>np.arange(k))&1).astype(np.int64)
    A=np.array([[(r>>j)&1 for j in range(k)] for r in F],dtype=np.int64)
    ind=[s for s in range(full+1) if not hasedge(s,F)]
    two={a|b for i,a in enumerate(ind) for b in ind[i:]}
    three={a|b for a in two for b in ind}
    if full in three:
        return "3-colorable",{},None
    tris=[(1<<i)|(1<<j)|(1<<h) for i,j,h in combinations(range(k),3)
          if A[i,j] and A[i,h] and A[j,h]]
    if any(all(s&t for t in tris) for s in ind):
        return "independent + triangle-free",{},None
    if k<=previously:
        return "previous order",{},None

    kernels=[]
    def add(M):
        a=int(np.gcd.reduce(np.abs(M).ravel()))
        kernels.append(M//max(1,a))

    # Integer Gram kernels exactly tight on an equally weighted triangle;
    # outside rows are the negative centered adjacency profiles to its tips.
    for tri in tris:
        C=A[:,np.flatnonzero(B[tri])]
        V=C.sum(axis=1,keepdims=True)-3*C
        for Z in (V,V*(C.sum(axis=1,keepdims=True)>=2)):
            K=Z@Z.T
            add(4*81-9*(K*K+A*np.maximum(0,81+18*K)))
    for s in three:
        if all((s|(1<<i)) not in three for i in range(k) if not (s>>i)&1):
            add(4-9*A+3*A*B[s,:,None]*B[s])
    types={}
    inds=set(ind)
    for s in range(1,full):
        if s in inds:
            types[s]=0
        elif not any(t&s==t for t in tris):
            types[s]=3
        elif (s.bit_count()<=previously or s in three or
              any(all(i&t for t in tris if t&s==t) for i in ind if i&s==i)):
            types[s]=4
    for s in range(1,full//2+1):
        t=full^s
        if s in types and t in types:
            x=B[s]
            g,h=4-types[s]*x,4-types[t]*(1-x)
            add(g[:,None]*h+h[:,None]*g-36*A*(x[:,None]!=x))

    cl=[s for s in range(1,full+1) if all(A[e] for e in combinations(np.flatnonzero(B[s]),2))]
    for s in [0]+cl:
        d=np.sqrt(1+8*B[s])
        lam,U=np.linalg.eigh(d[:,None]*A*d)
        neg=lam<0
        q=12
        T=np.rint(q*U[:,neg]*np.sqrt(-lam[neg])/d[:,None]).astype(np.int64)
        K=T@T.T
        add(4*q**4-9*(K*K+A*np.maximum(0,q**4+2*q*q*K)))
    keep={}
    for M in kernels:
        keep.setdefault(M.tobytes(),M)
    MM=np.array(list(keep.values()))
    dg=MM.diagonal(axis1=1,axis2=2)
    assert np.all((dg[:,:,None]+dg[:,None,:]-2*MM)[:,A==0]<=0)
    assert (k*k*int(np.max(np.abs(MM))))**2<2**62
    allm=(1<<len(MM))-1
    forms=np.array([MM@x for x in B])
    diag=np.einsum("smk,sk->sm",forms,B)
    ct=Counter()

    def pack(a):
        return [int.from_bytes(z.tobytes(),"little")
                for z in np.packbits(a,axis=1,bitorder="little")]
    @lru_cache(None)
    def row(s):
        v=B@forms[s].T
        pos=v>=0
        possible=((diag>=0)&(diag[s]>=0)&(pos|(v*v<=diag*diag[s])))
        return pack(pos),pack(possible)

    # A constant matrix is tested on each residual clique, in each order of
    # its <=3 remaining coordinates. All tests below are exact.
    @lru_cache(None)
    def chains(s):
        mx=[c for c in cl if c&s==c and not any(c!=d and c&d==c and d&s==d for d in cl)]
        out=[]
        for c in mx:
            for perm in permutations(np.flatnonzero(B[c]).tolist()):
                v=c
                ray=[]
                for i in perm:
                    ray.append(v)
                    v^=1<<i
                out.append(tuple(ray))
        return out or [()]

    @lru_cache(maxsize=180000)
    def cop(m,S):
        ct["exact face tests"]+=1
        h=len(S)
        X=[[int(forms[s,m]@B[t]) for t in S] for s in S]
        ds=[X[i][i] for i in range(h)]
        if min(ds)<0:
            return False
        if any(X[i][j]<0 and X[i][j]**2>ds[i]*ds[j] for i,j in combinations(range(h),2)):
            return False
        if h<=2:
            return True
        def drop(i):
            return cop(m,S[:i]+S[i+1:])
        for i in range(h):
            if min(X[i])>=0:
                return drop(i)
        for i,j in combinations(range(h),2):
            if X[i][j]>0 and X[i][j]**2>=ds[i]*ds[j]:
                # After positive diagonal normalization, transfer has
                # nonpositive curvature; one endpoint is enough at a minimum.
                assert ds[i]>0 and ds[j]>0
                return drop(i) and drop(j)
        if not all(drop(i) for i in range(h)):
            return False
        return not positive_solution(X)

    @lru_cache(None)
    def residual(s):
        nn=pp=allm
        for C in chains(s):
            for i,t in enumerate(C):
                r,z=row(t)
                for u in C[i:]:
                    nn&=r[u]
                    pp&=z[u]
        return nn,pp

    @lru_cache(None)
    def cross(a,s):
        nn=pp=allm
        r,z=row(a)
        for c in cl:
            if c&s==c:
                nn&=r[c]
                pp&=z[c]
        return nn,pp

    first=None
    def visit(s,anc,nn,pp):
        nonlocal first
        ct["prefixes"]+=1
        ways=math.factorial(s.bit_count())
        if time.monotonic()>=limit:
            ct["timed-out orders"]+=ways
            return
        a,b=residual(s)
        a &= nn
        b &= pp
        for v in anc:
            g,h=cross(v,s)
            a &= g
            b &= h
        if a:
            ct["entrywise orders"]+=ways
            return
        cs=chains(s)
        while b:
            bit=b&-b
            b^=bit
            m=bit.bit_length()-1
            if all(cop(m,tuple(sorted(anc+C))) for C in cs):
                ct["copositivity orders"]+=ways
                return
        r,z=row(s)
        n2,p2=nn&r[s],pp&z[s]
        for v in anc:
            n2 &= r[v]
            p2 &= z[v]
        if not p2 or s.bit_count()<=1:
            ct["unresolved orders"]+=ways
            if first is None:
                first=anc+(s,)
            return
        v=s
        while v:
            bit=v&-v
            v^=bit
            visit(s^bit,anc+(s,),n2,p2)
    visit(full,(),allm,allm)
    assert sum(ct[tag] for tag in ("entrywise orders","copositivity orders",
                                   "timed-out orders","unresolved orders"))==math.factorial(k)
    for f in (row,chains,cop,residual,cross):
        f.cache_clear()
    return ("all weight orders" if not (ct["unresolved orders"]+ct["timed-out orders"])
            else "partial"),dict(ct),first

parents=[]
for G in nx.graph_atlas_g():
    if len(G)!=7 or any(len(c)>3 for c in nx.find_cliques(G)):
        continue
    F=tuple(sum(1<<j for j in G[i]) for i in range(7))
    if maximal(F):
        parents.append(F)
assert len(parents)==7
prev=7
for n,expected in [(8,13),(9,35),(10,111)]:
    if time.monotonic()>stop-12:
        break
    parents=extend(parents)
    assert len(parents)==expected
    cache={}
    stat,nodes=Counter(),Counter()
    first=None
    for R in parents:
        F=compress(R)
        if F not in cache:
            if time.monotonic()>=stop:
                stat["not reached"]+=1
                continue
            cache[F]=check(F,prev,min(stop,time.monotonic()+(35 if n==8 else 9)))
            nodes.update(cache[F][1])
        kind,ct,u=cache[F]
        stat[kind]+=1
        if first is None and u is not None:
            first=(F,u)
    if not stat["not reached"] and not stat["partial"] and prev==n-1:
        prev=n
    print("order",n,"template counts",dict(stat),"prefix/face counts",dict(nodes),
          "all orders through",prev,"first unresolved",first,
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
