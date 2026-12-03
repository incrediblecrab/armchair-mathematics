```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
import numpy as np
import networkx as nx
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import factorial, gcd

masks = [0xf77f8db76ef, 0x16fff89af7af, 0xf7ff8d376ef, 0x1ceff8db76ef]
t = 10
n = 1 << t
I,J = np.triu_indices(t,1)
E = list(zip(I.tolist(),J.tolist()))
inc = ((np.arange(n)[:,None]>>np.arange(t))&1).astype(np.int64)
three = 3**np.arange(t)
code = (inc@three).tolist()
L,R = [np.zeros(1,dtype=int)],[np.zeros(1,dtype=int)]
for i in range(t):
    a,b = L[-1],R[-1]
    L.append(np.r_[a,a,a+(1<<i)])
    R.append(np.r_[b,b+(1<<i),b+(1<<i)])

def pool(A):
    B = {}
    def add(Q):
        Q = Q//int(np.gcd.reduce(np.abs(Q.ravel())))
        sh = 15-int(np.abs(Q).max()).bit_length()
        Q = Q<<sh if sh>=0 else Q>>(-sh)
        assert np.abs(Q).max()<32768
        B[Q.tobytes()] = Q
    def gram(G,d):
        assert np.abs(G).max()+d < 10**8
        add(9*d*d-16*np.maximum(G**2,(d*A+G)**2))
    def five(i,col):
        return i==t or any(
            all(not A[i,j] or col[j]!=c for j in range(i)) and five(i+1,col+[c])
            for c in range(min(5,2+max(col,default=-1))))
    assert five(0,[])
    add(45-64*A)
    unit = np.eye(4,dtype=np.int64)*12
    for K in combinations(range(t),4):
        if not all(A[i,j] for i,j in combinations(K,2)):
            continue
        choices = []
        sizes = []
        for i in range(t):
            s = np.flatnonzero(A[i,list(K)]==0)
            assert len(s)
            opts = list(unit[s])
            if len(s)>1:
                opts.append(unit[s].sum(axis=0)//len(s))
            sizes.append(len(s))
            choices.append(opts)
        for X in product(*choices):
            X = np.array(X)-3
            gram(X@X.T,144)
        X = np.array([s[-1] for s in choices])-3
        # The least-squares extension of the negative eigenspace of the
        # anchor multiplies the missing-color barycenter by its multiplicity.
        for a,b in product((1,2,3,4),(1,2,3,4,5,6)):
            coeff = np.select([np.array(sizes)==2,np.array(sizes)==3],[a,b],default=2)
            Y = X*coeff[:,None]
            gram(Y@Y.T,576)
    rng = np.random.default_rng(4113)
    def numerical(w):
        u = np.sqrt(w)
        e,V = np.linalg.eigh(A*u[:,None]*u)
        H = np.rint(48*V*np.sqrt(np.maximum(-e,0))/u[:,None]).astype(np.int64)
        gram(H@H.T,48**2)
    for beta in (0,1,3,5):
        for j in range(1 if beta==0 else 25):
            numerical(np.exp(rng.uniform(-beta,0,t)))
    # Target prefix rays on which the uniform 5-color density bound fails.
    for T in range(1,n):
        h = inc[T]
        if 64*(h@A@h)>45*h.sum()**2:
            for light in (1/8,1/64):
                numerical(light+(1-light)*h)
    return np.array(list(B.values()))

def run(m,limit):
    start = time.monotonic()
    A = np.zeros((t,t),dtype=np.int64)
    A[I,J] = A[J,I] = [(m>>i)&1 for i in range(len(E))]
    B = pool(A)
    M = len(B)
    store = np.zeros((3**t,(M+7)//8),dtype=np.uint8)
    for j in range(0,M,16):
        ch = B[j:j+16]
        diag = np.einsum("ni,kij,nj->nk",inc,ch,inc,optimize=True)
        a = np.zeros((1,len(ch)),dtype=np.int64)
        for i in range(t):
            s = inc[:1<<i,:i] @ ch[:,i,:i].T
            x = a+s[L[i]]
            a = np.concatenate((a,x,x+s[R[i]]+ch[:,i,i]))
        d,e = diag[L[t]],diag[R[t]]
        ok = (d>=0)&(e>=0)&((a>=0)|(((t-1)*a)**2<=d*e))
        store[:,j//8:(j+len(ch)+7)//8] = np.packbits(ok,axis=1,bitorder="little")
    good = [int.from_bytes(row,"little") for row in store]
    del store
    tail = good.copy()
    free = [0]*n
    for T in range(n-1,-1,-1):
        more = [i for i in range(t) if not T>>i&1]
        S = T
        while True:
            k = code[S]+code[T]
            b = tail[k]
            for i in more:
                b &= tail[k+int(three[i])]
                if not b:
                    break
            tail[k] = b
            if not S:
                break
            S = (S-1)&T
        f = tail[2*code[T]]
        for i in more:
            f &= free[T|1<<i]
        free[T] = f

    vec = list(map(tuple,inc.tolist()))
    lookup = {v:i for i,v in enumerate(vec)}
    def midpoint(i,j):
        # The positive sum of any two extremal rays splits their cone.
        a,b = vec[i],vec[j]
        p,q = sum(a),sum(b)
        g = gcd(p,q)
        v = [x*(q//g)+y*(p//g) for x,y in zip(a,b)]
        g = gcd(*v)
        v = tuple(x//g for x in v)
        if sum(v)>2**18:
            v = tuple(x+y for x,y in zip(a,b))
            g = gcd(*v)
            v = tuple(x//g for x in v)
        if sum(v)>2**18:
            return -1
        k = lookup.get(v)
        if k is None:
            k = len(vec)
            lookup[v] = k
            vec.append(v)
        return k

    @lru_cache(maxsize=256)
    def info(i):
        v = np.array(vec[i],dtype=np.int64)
        b = B@v
        d = b@v
        s = np.sqrt(np.maximum(d,0)).astype(np.int64)
        s -= s*s>np.maximum(d,0)
        assert (s*s<=np.maximum(d,0)).all()
        return b,d,s

    @lru_cache(maxsize=180000)
    def pair(i,j):
        if i<n and j<n and ((i&j)==i or (i&j)==j):
            return good[code[i]+code[j]]
        b,d,s = info(i)
        _,e,u = info(j)
        a = b@np.array(vec[j],dtype=np.int64)
        ok = (d>=0)&(e>=0)&((t-1)*a>=-s*u)
        return int.from_bytes(np.packbits(ok,bitorder="little"),"little")

    allbits = (1<<M)-1
    stats = Counter()
    failures = []
    def refine(ids,depth,budget):
        budget[0] -= 1
        P = [(i,j,pair(min(ids[i],ids[j]),max(ids[i],ids[j]))) for i,j in E]
        avail = allbits
        for _,_,b in P:
            avail &= b
        if avail:
            stats["subcones closed"] += 1
            return True
        if depth>=9 or budget[0]<=0:
            return False
        # Find a bisection where the two opposite facets already admit
        # certificates, then prefer one closing both children immediately.
        omit = [allbits]*t
        for i,j,b in P:
            for k in range(t):
                if k!=i and k!=j:
                    omit[k] &= b
        candidates = sorted(E,key=lambda ij:(
            int(bool(omit[ij[0]]))+int(bool(omit[ij[1]])),
            -pair(min(ids[ij[0]],ids[ij[1]]),max(ids[ij[0]],ids[ij[1]])).bit_count()
        ),reverse=True)
        best = None
        for r,(i,j) in enumerate(candidates[:6]):
            u = midpoint(ids[i],ids[j])
            if u<0:
                continue
            both = allbits
            for k in range(t):
                if k!=i and k!=j:
                    both &= pair(min(ids[k],u),max(ids[k],u))
            a = omit[i]&both&pair(min(ids[j],u),max(ids[j],u))
            b = omit[j]&both&pair(min(ids[i],u),max(ids[i],u))
            score = int(bool(a))+int(bool(b))
            if score==2:
                stats["double facet closure"] += 1
                return True
            if best is None or score>best[0]:
                best = score,i,j,u,a,b
        if best is None:
            return False
        _,i,j,u,a,b = best
        return ((bool(a) or refine(ids[:i]+(u,)+ids[i+1:],depth+1,budget))
                and (bool(b) or refine(ids[:j]+(u,)+ids[j+1:],depth+1,budget)))

    G = nx.from_numpy_array(A)
    aut = [tuple(p[i] for i in range(t)) for p in
           nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    counts = Counter()
    def visit(T,chain,order,avail,stab,mult):
        rem = t-len(order)
        if time.monotonic()-start>limit:
            counts["unexamined"] += mult*factorial(rem)
            return
        f = avail & free[T]
        if f:
            for s in chain:
                f &= tail[code[s]+code[T]]
                if not f:
                    break
        if f or (rem==0 and avail):
            counts["whole-chamber pair certificate"] += mult*factorial(rem)
            return
        if not rem:
            if refine(chain,0,[30]):
                counts["subdivided chamber certificate"] += mult
            else:
                counts["unproved"] += mult
                if len(failures)<4:
                    failures.append(order)
            return
        used = set()
        for i in range(t):
            if T>>i&1 or i in used:
                continue
            orbit = {p[i] for p in stab}
            used.update(orbit)
            U = T | (1<<i)
            b = avail & good[2*code[U]] & good[code[U]+code[n-1]]
            if b:
                for s in chain:
                    b &= good[code[U]+code[s]]
                    if not b:
                        break
            visit(U,chain+(U,),order+(i,),b,[p for p in stab if p[i]==i],mult*len(orbit))
    visit(0,(),(),good[2*code[-1]],aut,1)
    assert sum(counts.values())==factorial(t)
    print(hex(m),"witnesses",M,"chambers",dict(counts),"refinement",dict(stats),
          "distinct rays",len(vec),"sample unproved",failures,
          "seconds",round(time.monotonic()-start,2),flush=True)
    pair.cache_clear()
    info.cache_clear()

for m in masks:
    run(m,62)
```
