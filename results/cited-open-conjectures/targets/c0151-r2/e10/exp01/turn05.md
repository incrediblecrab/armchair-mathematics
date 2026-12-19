```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
import numpy as np
import networkx as nx
from collections import Counter
from itertools import combinations, product
from math import factorial, gcd

envelopes = [(9,0x7ff9ad75f),(10,0xf7ff8d376ef),(10,0x16fff89af7af),
             (10,0xf77f8db76ef),(10,0x1ceff8db76ef),(10,0x6fffcebb66f),
             (10,0xfffb8d35ebf)]

def unpack(t,m):
    A = np.zeros((t,t),dtype=np.int64)
    for k,(i,j) in enumerate(combinations(range(t),2)):
        A[i,j] = A[j,i] = m >> k & 1
    return A

def pool(A):
    t = len(A)
    out = {}
    def add(Q):
        Q = Q // int(np.gcd.reduce(np.abs(Q.ravel())))
        assert int(np.abs(Q).max())*t*t < 2**60
        out[Q.tobytes()] = Q
    # chi <= 5, checked independently below.
    add(45-64*A)
    def addgram(G,d):
        # Z=G/d. Either the envelope edge survives or it does not.
        assert int(np.abs(G).max()+d) < 10**8
        add(9*d*d-16*np.maximum(G**2,(d*A+G)**2))
    E = nx.from_numpy_array(A)
    assert max(map(len,nx.find_cliques(E)))==4
    def five(i,col):
        if i==t:
            return True
        for c in range(min(5,max(col,default=-1)+2)):
            if all(not A[i,j] or col[j]!=c for j in range(i)):
                if five(i+1,col+[c]):
                    return True
        return False
    assert five(0,[])
    # Include simplex Gram corrections from every four-clique. Outsiders
    # can use a missing color or the barycenter of all their missing colors.
    for K in combinations(range(t),4):
        if not all(A[i,j] for i,j in combinations(K,2)):
            continue
        choices = []
        unit = 12*np.eye(4,dtype=np.int64)
        for i in range(t):
            J = [j for j in range(4) if not A[i,K[j]]]
            opts = [unit[j] for j in J]
            if len(J)>1:
                opts.append(unit[J].sum(axis=0)//len(J))
            choices.append(opts)
        for rows in product(*choices):
            B = np.array(rows)
            addgram(B@B.T-36,144)

    rng = np.random.default_rng(4113)
    for beta in (0,1,3,5):
        for j in range(1 if beta==0 else 25):
            w = np.exp(rng.uniform(-beta,0,t))
            u = np.sqrt(w)
            e,V = np.linalg.eigh(A*u[:,None]*u)
            H = np.rint(32*V*np.sqrt(np.maximum(-e,0))/u[:,None]).astype(np.int64)
            addgram(H@H.T,32**2)
    return list(out.values())

def run(A,deadline):
    t = len(A)
    n = 1<<t
    full = n-1
    Qs = pool(A)
    M = len(Qs)
    # A chamber w[v1]>=...>=w[vt]>=0 is the nonnegative span
    # of the t indicator vectors of its nested prefixes. If one Q has
    # 1_S' Q 1_T >= 0 for all its prefix pairs, it certifies the chamber.
    # Cache those tests over all S subset T, indexing by ternary digits.
    inc = ((np.arange(n)[:,None]>>np.arange(t))&1).astype(np.int64)
    three = (3**np.arange(t)).astype(np.int64)
    code = (inc@three).tolist()
    L,R = [np.zeros(1,dtype=int)],[np.zeros(1,dtype=int)]
    for i in range(t):
        a,b = L[-1],R[-1]
        L.append(np.r_[a,a,a+(1<<i)])
        R.append(np.r_[b,b+(1<<i),b+(1<<i)])
    storage = np.zeros((3**t,(M+7)//8),dtype=np.uint8)
    for j in range(0,M,32):
        chunk = np.array(Qs[j:j+32])
        h = len(chunk)
        arr = np.zeros((1,h),dtype=np.int64)
        for i in range(t):
            s = inc[:1<<i,:i] @ chunk[:,i,:i].T
            x = arr+s[L[i]]
            arr = np.concatenate((arr,x,x+s[R[i]]+chunk[:,i,i]))
        storage[:,j//8:(j+h+7)//8] = np.packbits(arr>=0,axis=1,bitorder="little")
    good = [int.from_bytes(row,"little") for row in storage]
    del storage
    # tail[S,T] certifies this S against all supersets of T.
    # free[T] certifies every nested pair in the upward interval above T.
    tail = good.copy()
    free = [0]*n
    for T in range(full,-1,-1):
        more = [i for i in range(t) if not (T>>i)&1]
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

    G = nx.from_numpy_array(A)
    aut = [tuple(p[i] for i in range(t)) for p in
           nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    facts = [factorial(i) for i in range(t+1)]
    stats = Counter()
    misses = []
    def visit(T,chain,order,avail,stab,mult):
        rem = t-len(order)
        stats["nodes"] += 1
        if not avail or time.monotonic()>deadline:
            kind = "uncovered" if not avail else "unexamined"
            stats[kind] += mult*facts[rem]
            if len(misses)<4 and not avail:
                misses.append(order)
            return
        f = avail & free[T]
        if f:
            for c in chain:
                f &= tail[c+code[T]]
                if not f:
                    break
        if f or rem==0:
            stats["proved"] += mult*facts[rem]
            return
        done = set()
        for i in range(t):
            if (T>>i)&1 or i in done:
                continue
            orbit = {p[i] for p in stab}
            done.update(orbit)
            U = T | (1<<i)
            c = code[U]
            b = avail & good[2*c] & good[c+code[full]]
            if b:
                for a in chain:
                    b &= good[c+a]
                    if not b:
                        break
            visit(U,chain+(c,),order+(i,),b,[p for p in stab if p[i]==i],mult*len(orbit))
    visit(0,(),(),good[2*code[full]],aut,1)
    assert sum(stats[k] for k in ("proved","uncovered","unexamined"))==factorial(t)
    return M,len(aut),dict(stats),misses

start = time.monotonic()
for t,m in envelopes:
    if time.monotonic()-start>247:
        break
    tic = time.monotonic()
    M,g,stats,misses = run(unpack(t,m),min(start+255,tic+32))
    print("order",t,"envelope",hex(m),"exact rational quadratics",M,
          "automorphisms",g,"unbounded-weight chambers",stats,
          "sample unproved prefixes",misses,
          "seconds",round(time.monotonic()-tic,2),flush=True)
```
