```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
import numpy as np
import networkx as nx
from collections import Counter
from itertools import combinations, product
from math import factorial
from scipy.optimize import linprog

masks = [0x6fffcebb66f, 0xf77f8db76ef, 0x16fff89af7af,
         0xf7ff8d376ef, 0x1ceff8db76ef]
t = 10
scale = 1 << 14
I,J = np.triu_indices(t,1)
E = len(I)
inc = ((np.arange(1<<t)[:,None]>>np.arange(t))&1).astype(np.int64)
full = (1<<t)-1
three = 3**np.arange(t)
code = (inc@three).tolist()
L,R = [np.zeros(1,dtype=int)],[np.zeros(1,dtype=int)]
for i in range(t):
    a,b = L[-1],R[-1]
    L.append(np.r_[a,a,a+(1<<i)])
    R.append(np.r_[b,b+(1<<i),b+(1<<i)])
aux = np.zeros((t+E,E))
aux[I,np.arange(E)] = aux[J,np.arange(E)] = 1
aux[t:] = -np.eye(E)

def pool(m):
    A = np.zeros((t,t),dtype=np.int64)
    A[I,J] = A[J,I] = [(m>>i)&1 for i in range(E)]
    def five(i,col):
        return i==t or any(
            all(not A[i,j] or col[j]!=c for j in range(i)) and five(i+1,col+[c])
            for c in range(min(5,2+max(col,default=-1))))
    assert five(0,[])
    Q = {}
    def add(B):
        B = B//int(np.gcd.reduce(np.abs(B.ravel())))
        shift = scale.bit_length()-int(np.abs(B).max()).bit_length()
        B = B << shift if shift>=0 else B >> (-shift)
        assert np.abs(B).max()<2*scale
        Q[B.tobytes()] = B
    def gram(G,d):
        assert int(np.abs(G).max()+d)<10**8
        add(9*d*d-16*np.maximum(G**2,(d*A+G)**2))
    add(45-64*A)
    unit = 12*np.eye(4,dtype=np.int64)
    for K in combinations(range(t),4):
        if not all(A[i,j] for i,j in combinations(K,2)):
            continue
        choices = []
        for i in range(t):
            s = np.flatnonzero(A[i,list(K)]==0)
            assert len(s)
            opts = list(unit[s])
            if len(s)>1:
                opts.append(unit[s].sum(axis=0)//len(s))
            choices.append(opts)
        for B in product(*choices):
            B = np.array(B)
            gram(B@B.T-36,144)
    rng = np.random.default_rng(4113)
    for beta in (0,1,3,5):
        for j in range(1 if beta==0 else 25):
            u = np.exp(rng.uniform(-beta/2,0,t))
            e,V = np.linalg.eigh(A*u[:,None]*u)
            H = np.rint(32*V*np.sqrt(np.maximum(-e,0))/u[:,None]).astype(np.int64)
            gram(H@H.T,1024)
    return A,np.array(list(Q.values()))

def psd(Q):
    D = Q.diagonal()
    if min(D)<0:
        return False
    M = np.minimum(Q,0)
    active = np.flatnonzero(np.any(M<0,axis=1))
    M = M[np.ix_(active,active)].tolist()
    for j,k in enumerate(active):
        M[j][j] = int(D[k])
    den = 1
    while M:
        a = M[0][0]
        if a<0 or (a==0 and any(M[0][1:])):
            return False
        if a==0:
            M = [r[1:] for r in M[1:]]
        else:
            N = [[a*M[i][j]-M[i][0]*M[0][j]
                  for j in range(1,len(M))] for i in range(1,len(M))]
            assert all(x%den==0 for row in N for x in row)
            M = [[x//den for x in row] for row in N]
            den = a
    return True

def run(mask,limit):
    start = time.monotonic()
    A,B = pool(mask)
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
        # Allocate at most 1/(t-1) of each prefix diagonal to each
        # troublesome pair; the resulting two-by-two blocks are PSD.
        good = (d>=0)&(e>=0)&((a>=0)|(((t-1)*a)**2<=d*e))
        store[:,j//8:(j+len(ch)+7)//8] = np.packbits(good,axis=1,bitorder="little")
    good = [int.from_bytes(row,"little") for row in store]
    del store
    tail = good.copy()
    free = [0]*(1<<t)
    for T in range(full,-1,-1):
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

    stats = Counter()
    examples = []
    G = nx.from_numpy_array(A)
    aut = [tuple(p[i] for i in range(t)) for p in
           nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    # Compute expensive chamber certificates only on whole chambers
    # not discharged by the precomputed prefix tests.
    cache = []
    def chamber(order):
        P = np.array(order)
        Q = B[:,P][:,:,P].cumsum(axis=1).cumsum(axis=2)
        D = Q.diagonal(axis1=1,axis2=2)
        O = Q[:,I,J]
        gooddiag = (D>=0).all(axis=1)
        deg = (Q<0).sum(axis=2)
        bad = ((np.minimum(O,0)**2)*(deg[:,I]*deg[:,J]) >
               np.maximum(D[:,I],0)*np.maximum(D[:,J],0))
        if (gooddiag & ~bad.any(axis=1)).any():
            return "degree allocation"
        rank = np.argsort(20*(D<0).sum(axis=1)+bad.sum(axis=1)
                          +np.maximum(-O.min(axis=1),0)/(8*scale),kind="stable")
        if any(psd(Q[j]) for j in rank[:18] if gooddiag[j]):
            return "exact PSD"
        for ix,w in cache[-12:]:
            if psd(np.einsum("i,ijk->jk",w,Q[ix])):
                return "cached mixture"
        fail = np.flatnonzero(bad[rank[0]])
        ix = np.unique(np.r_[0,rank[:36],np.argmax(D,axis=0),
                             np.argmax(O[:,fail],axis=0) if len(fail) else
                             np.empty(0,dtype=int)])
        for ix in (ix, np.arange(M)):
            K = len(ix)
            base = np.column_stack((D[ix],O[ix])).T/scale
            U = np.column_stack((-base,aux,np.ones(t+E)))
            sol = linprog(np.r_[np.zeros(K+E),-1.],A_ub=U,b_ub=np.zeros(t+E),
                          A_eq=np.r_[np.ones(K),np.zeros(E+1)][None,:],b_eq=[1.],
                          bounds=[(0,None)]*(K+E)+[(None,None)],method="highs")
            if sol.success and sol.x[-1]>=-1e-8:
                for den in (1000,10**6,10**9):
                    w = np.rint(den*sol.x[:K]).astype(np.int64)
                    s = w>0
                    if s.any() and psd(np.einsum("i,ijk->jk",w[s],Q[ix[s]])):
                        cache.append((ix[s],w[s]))
                        return "new mixture"
        return "uncovered"

    def visit(T,chain,order,avail,stab,mult):
        rem = t-len(order)
        if time.monotonic()-start>limit:
            stats["unexamined"] += mult*factorial(rem)
            return
        f = avail & free[T]
        if f:
            for c in chain:
                f &= tail[c+code[T]]
                if not f:
                    break
        if f or (rem==0 and avail):
            stats["uniform pair allocation"] += mult*factorial(rem)
            return
        if not rem:
            kind = chamber(order)
            stats[kind] += mult
            if kind=="uncovered" and len(examples)<4:
                examples.append(order)
            return
        done = set()
        for i in range(t):
            if T>>i&1 or i in done:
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
    assert sum(stats.values())==factorial(t)
    print(hex(mask),"order-chamber census",dict(stats),"sample unproved orders",examples,
          "seconds",round(time.monotonic()-start,2),flush=True)

for m in masks:
    run(m,49)
```
