```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
from itertools import combinations, combinations_with_replacement, product
from math import factorial
from collections import Counter
import numpy as np
import networkx as nx
from scipy.optimize import linprog

# In one order chamber write w = sum_i x_i v_i, with v_i its prefix
# indicators. Unlike a constant mixture, a cubic certificate may select
# a different mixture of quadratic witnesses at each prefix:
# sum_i x_i sum_h a[i,h] (w' Q_h w), a[i,h] >= 0.
# Nonnegative monomial coefficients suffice. Only integer checks accept.
t = 10
n = 1 << t
I,J = np.triu_indices(t,1)
E = list(combinations(range(t),2))
P,U = np.triu_indices(t)
trip = np.array(list(combinations_with_replacement(range(t),3))).T
i0,i1,i2 = trip
nr = len(i0)
three = 3**np.arange(t)
inc = ((np.arange(n)[:,None]>>np.arange(t))&1).astype(np.int64)
code = (inc@three).tolist()
L,R = np.zeros(1,dtype=int),np.zeros(1,dtype=int)
levels = []
for k in range(t):
    levels.append((L,R))
    L,R = np.r_[L,L,L+(1<<k)],np.r_[R,R+(1<<k),R+(1<<k)]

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
        for a,b in product((1,2,3,4),(1,2,3,4,5,6)):
            c = np.select([np.array(sizes)==2,np.array(sizes)==3],[a,b],default=2)
            Y = X*c[:,None]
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
    for T in range(1,n):
        h = inc[T]
        if 64*(h@A@h)>45*h.sum()**2:
            for light in (1/8,1/64):
                numerical(light+(1-light)*h)
    return np.array(list(B.values()))

def run(mask,limit):
    start = time.monotonic()
    A = np.zeros((t,t),dtype=np.int64)
    A[I,J] = A[J,I] = [(mask>>k)&1 for k in range(len(E))]
    B = pool(A)
    M = len(B)
    store = np.zeros((3**t,(M+7)//8),dtype=np.uint8)
    for j in range(0,M,16):
        ch = B[j:j+16]
        diag = np.einsum("ni,kij,nj->nk",inc,ch,inc,optimize=True)
        a = np.zeros((1,len(ch)),dtype=np.int64)
        for k,(l,r) in enumerate(levels):
            s = inc[:1<<k,:k] @ ch[:,k,:k].T
            x = a+s[l]
            a = np.concatenate((a,x,x+s[r]+ch[:,k,k]))
        d,e = diag[L],diag[R]
        ok = (d>=0)&(e>=0)&((a>=0)|(((t-1)*a)**2<=d*e))
        store[:,j//8:(j+len(ch)+7)//8] = np.packbits(ok,axis=1,bitorder="little")
    good = [int.from_bytes(row,"little") for row in store]
    del store
    tail = good.copy()
    free = [0]*n
    for T in range(n-1,-1,-1):
        more = [int(three[i]) for i in range(t) if not T>>i&1]
        S = T
        while True:
            k = code[S]+code[T]
            b = tail[k]
            for z in more:
                b &= tail[k+z]
                if not b:
                    break
            tail[k] = b
            if not S:
                break
            S = (S-1)&T
        f = tail[2*code[T]]
        for i in range(t):
            if not T>>i&1:
                f &= free[T|1<<i]
        free[T] = f

    # A cached integer certificate is evaluated in the original coordinates:
    # each nonzero coefficient row supplies one combined quadratic, indexed
    # by its rank in the order, rather than a particular vertex labeling.
    cache = []
    stats = Counter()
    details = Counter()
    failures = []
    def accept(cert,order):
        Q = cert[:,order][:,:,order].cumsum(axis=1).cumsum(axis=2)
        return bool(np.min(Q[i0,i1,i2]+Q[i1,i0,i2]+Q[i2,i0,i1])>=0)

    def cubic(order):
        for j in range(len(cache)-1,max(-1,len(cache)-49),-1):
            if accept(cache[j],order):
                cache.append(cache.pop(j))
                return "cached cubic"
        P0 = np.array(order)
        Q = B[:,P0][:,:,P0].cumsum(axis=1).cumsum(axis=2)
        sizes = np.arange(1,t+1)
        V = Q / (sizes[:,None]*sizes*16384)
        # Try witnesses that are locally good on two rays, on the whole
        # chamber, and near its individual rays. LP proposes only.
        vals = V[:,P,U]
        rank = np.argsort(vals.min(axis=1))[::-1]
        worst = np.argsort(vals[rank[0]])[:10]
        h = V.mean(axis=1)
        for width in (4,12):
            cols = []
            for i in range(t):
                focus = .55*V[:,i,i]+.30*h[:,i]+.15*V.mean(axis=(1,2))
                cand = np.unique(np.r_[0,rank[:width],
                    np.argsort(focus)[-width:],
                    np.argsort(.6*V[:,i,:].min(axis=1)+.4*vals.min(axis=1))[-width:],
                    np.argmax(vals[:,worst]+.3*focus[:,None],axis=0)])
                cols.extend((i,int(j)) for j in cand)
            row,idx = np.array(cols).T
            K = len(idx)
            # Sum over the three choices of multiplier; repeated indices
            # occur with their correct relative multiplicities.
            C = ((i0[:,None]==row)*Q[idx[:,None],i1,i2].T+
                 (i1[:,None]==row)*Q[idx[:,None],i0,i2].T+
                 (i2[:,None]==row)*Q[idx[:,None],i0,i1].T)
            # Permit independent per-prefix normalization. Only a nonzero
            # nonnegative polynomial multiplier somewhere is needed, by
            # continuity from the open chamber.
            C = C*sizes[row]
            possible = C.max(axis=1)>0
            mag = np.maximum(1,np.abs(C).max(axis=1))
            lp = linprog(np.r_[np.zeros(K),-1.],
                         A_ub=np.column_stack((-C/mag[:,None],possible.astype(float))),
                         b_ub=np.zeros(nr),A_eq=np.r_[np.ones(K),0][None,:],
                         b_eq=[1.],bounds=[(0,None)]*K+[(None,None)],method="highs")
            if not lp.success or lp.x[-1]<-1e-8:
                continue
            for den in (100,10**4,10**7,10**9):
                w = np.rint(np.maximum(0,lp.x[:K])*den).astype(np.int64)
                if not w.any() or np.min(C@w)<0:
                    continue
                cert = np.zeros((t,t,t),dtype=np.int64)
                for k in np.flatnonzero(w):
                    cert[row[k]] += int(w[k])*int(sizes[row[k]])*B[idx[k]]
                # Largest intermediate in the cumulative sums and final
                # three-term addition is bounded before integer replay.
                assert int(np.abs(cert).max())*3*t*t<2**62
                assert accept(cert,order)
                cache.append(cert)
                details["max nonzero multipliers"] = max(details["max nonzero multipliers"],
                                                        int((w>0).sum()))
                return "new cubic"
        return "unproved"

    G = nx.from_numpy_array(A)
    aut = [tuple(p[i] for i in range(t)) for p in
           nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    def visit(T,chain,order,avail,stab,mult):
        rem = t-len(order)
        if time.monotonic()-start>limit:
            stats["unexamined"] += mult*factorial(rem)
            return
        f = avail & free[T]
        if f:
            for s in chain:
                f &= tail[code[s]+code[T]]
                if not f:
                    break
        if f or (rem==0 and avail):
            stats["quadratic pair certificate"] += mult*factorial(rem)
            return
        if not rem:
            kind = cubic(order)
            stats[kind] += mult
            if kind=="unproved" and len(failures)<4:
                failures.append(order)
            return
        seen = set()
        for i in range(t):
            if T>>i&1 or i in seen:
                continue
            orb = {p[i] for p in stab}
            seen.update(orb)
            U0 = T | (1<<i)
            b = avail & good[2*code[U0]] & good[code[U0]+code[-1]]
            if b:
                for s in chain:
                    b &= good[code[U0]+code[s]]
                    if not b:
                        break
            visit(U0,chain+(U0,),order+(i,),b,[p for p in stab if p[i]==i],mult*len(orb))
    visit(0,(),(),good[2*code[-1]],aut,1)
    assert sum(stats.values())==factorial(t)
    print(hex(mask),"order chambers",dict(stats),"LP details",dict(details),
          "sample unproved",failures,"seconds",round(time.monotonic()-start,2),flush=True)

for m in (0xf77f8db76ef,0x16fff89af7af,0xf7ff8d376ef,0x1ceff8db76ef):
    run(m,62)
```
