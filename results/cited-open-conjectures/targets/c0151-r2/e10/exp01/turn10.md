```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
from itertools import combinations, product
from math import factorial
from collections import Counter
import networkx as nx
import numpy as np
from scipy.optimize import minimize

# Train rational PSD witnesses on the actual order chambers missed by the
# obstruction-constrained edge census, rather than drawing more random Grams.
t = 10
N = 1 << t
I,J = np.triu_indices(t,1)
ii,jj = np.triu_indices(t)
inc = ((np.arange(N)[:,None] >> np.arange(t)) & 1).astype(np.int64)
three = 3**np.arange(t)
code = inc @ three
L = R = np.zeros(1,dtype=int)
levels = []
for k in range(t):
    levels.append((L,R))
    L,R = np.r_[L,L,L+(1<<k)],np.r_[R,R+(1<<k),R+(1<<k)]
V = np.tril(np.ones((t,t)))/np.arange(1,t+1)[:,None]
unit = 12*np.eye(4,dtype=np.int64)
rng = np.random.default_rng(90731)

def small(Q):
    Q = Q//int(np.gcd.reduce(np.abs(Q.ravel())))
    sh = 15-int(np.abs(Q).max()).bit_length()
    Q = Q<<sh if sh>=0 else Q>>(-sh)
    assert int(np.abs(Q).max()) <= 32768
    return Q

def fromgram(A,G,d):
    assert int(np.abs(G).max()+d) < 10**8
    return small(9*d*d-16*np.maximum(G*G,(d*A+G)**2))

def build(A):
    def five(i,col):
        return i==t or any(
            all(not A[i,j] or col[j]!=c for j in range(i)) and five(i+1,col+[c])
            for c in range(min(5,2+max(col,default=-1))))
    assert five(0,[])
    Q = {}
    def add(q):
        Q[q.tobytes()] = q
    add(small(45-64*A))
    roots = []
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
        sizes = np.array(sizes)
        for X in product(*choices):
            X = np.array(X)-3
            add(fromgram(A,X@X.T,144))
        X = np.array([s[-1] for s in choices])-3
        roots.append((K,sizes,X/12))
        for a,b in product((1,2,3,4),(1,2,3,4,5,6)):
            c = np.select([sizes==2,sizes==3],[a,b],default=2)
            Y = X*c[:,None]
            add(fromgram(A,Y@Y.T,576))
    rand = np.random.default_rng(4113)
    def spectral(w):
        u = np.sqrt(w)
        e,H = np.linalg.eigh(A*u[:,None]*u)
        H = np.rint(48*H*np.sqrt(np.maximum(-e,0))/u[:,None]).astype(np.int64)
        add(fromgram(A,H@H.T,48**2))
    for beta in (0,1,3,5):
        for j in range(1 if beta==0 else 25):
            spectral(np.exp(rand.uniform(-beta,0,t)))
    for h in inc[1:]:
        if 64*(h@A@h)>45*h.sum()**2:
            for light in (1/8,1/64):
                spectral(light+(1-light)*h)
    return roots,np.array(list(Q.values()))

def compatible(ch):
    d = np.einsum("ni,kij,nj->nk",inc,ch,inc,optimize=True)
    a = np.zeros((1,len(ch)),dtype=np.int64)
    for k,(l,r) in enumerate(levels):
        s = inc[:1<<k,:k] @ ch[:,k,:k].T
        x = a+s[l]
        a = np.concatenate((a,x,x+s[r]+ch[:,k,k]))
    u,v = d[L],d[R]
    return (u>=0)&(v>=0)&((a>=0)|((9*a)**2<=u*v))

def missed(A,B):
    M = len(B)
    store = np.zeros((3**t,(M+7)//8),dtype=np.uint8)
    for j in range(0,M,16):
        ch = B[j:j+16]
        store[:,j//8:(j+len(ch)+7)//8] = np.packbits(
            compatible(ch),axis=1,bitorder="little")
    good = [int.from_bytes(row,"little") for row in store]
    tail = good.copy()
    free = [0]*N
    cd = code.tolist()
    for T in range(N-1,-1,-1):
        more = [i for i in range(t) if not T>>i&1]
        S = T
        while True:
            k = cd[S]+cd[T]
            b = tail[k]
            for i in more:
                b &= tail[k+int(three[i])]
                if not b:
                    break
            tail[k] = b
            if not S:
                break
            S = (S-1)&T
        f = tail[2*cd[T]]
        for i in more:
            f &= free[T|1<<i]
        free[T] = f
    G = nx.from_numpy_array(A)
    aut = [tuple(p[i] for i in range(t)) for p in
           nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    orders,mults = [],[]
    def visit(T,chain,order,avail,stab,mult):
        f = avail & free[T]
        for c in chain:
            if not f:
                break
            f &= tail[c+cd[T]]
        if f or (len(order)==t and avail):
            return
        if len(order)==t:
            orders.append(order)
            mults.append(mult)
            return
        done = set()
        for i in range(t):
            if T>>i&1 or i in done:
                continue
            orbit = {p[i] for p in stab}
            done.update(orbit)
            U = T | (1<<i)
            c = cd[U]
            b = avail & good[2*c] & good[c+cd[-1]]
            for a in chain:
                if not b:
                    break
                b &= good[c+a]
            visit(U,chain+(c,),order+(i,),b,[p for p in stab if p[i]==i],mult*len(orbit))
    visit(0,(),(),good[2*cd[-1]],aut,1)
    return np.array(orders,dtype=int).reshape(-1,t),np.array(mults,dtype=int)

def train(A,roots,p,stats):
    # The rank-three Gram is parametrized by zero-sum four-vectors.
    # This keeps a balanced K4 face exactly tight even after rationalization.
    Ap = A[np.ix_(p,p)]
    def deficits(Y):
        G = Y@Y.T
        Z = G + Ap*(G>=-.5)
        H = V @ (.5625-Z*Z) @ V.T
        r = np.sqrt(np.maximum(H.diagonal(),0))
        return H+r[:,None]*r/9,Z,r
    starts = []
    for K,sizes,Y in roots:
        for u in (1,2):
            Z = Y[p]*np.where(sizes[p]==1,1,u)[:,None]
            H,_,_ = deficits(Z)
            loss = np.minimum(H,0)
            starts.append((float((loss*loss).sum()),K,sizes,Z))
    starts.sort(key=lambda z:z[0])
    tried = set()
    for release in (False,True):
        for _,K,sizes,Y0 in starts:
            key = (K,release)
            if key in tried:
                continue
            if sum(k[1]==release for k in tried)>=4:
                break
            tried.add(key)
            active = ~np.isin(p,K) if release else sizes[p]>1
            if not active.any():
                continue
            mass = V@active.astype(float)
            margin = .0008*(mass[:,None]+mass-mass[:,None]*mass)
            def fg(x):
                Y = Y0.copy()
                X = x.reshape(-1,4)
                Y[active] = X-X.mean(axis=1,keepdims=True)
                H,Z,r = deficits(Y)
                F = np.minimum(H-margin,0)
                D = 2*F
                diag = np.arange(t)
                D = D.copy()
                D[diag,diag] += (2*F@r)*np.where(r>1e-6,1/(9*np.maximum(r,1e-6)),0)
                dG = (-2*Z)*(V.T@D@V)
                dY = (dG+dG.T)@Y
                g = dY[active]
                return 100*float((F*F).sum()),100*(g-g.mean(axis=1,keepdims=True)).ravel()
            res = minimize(fg,Y0[active].ravel(),jac=True,method="L-BFGS-B",
                           options={"maxiter":100,"ftol":1e-14,"gtol":1e-9})
            stats["fit attempts"] += 1
            Y = Y0.copy()
            X = res.x.reshape(-1,4)
            Y[active] = X-X.mean(axis=1,keepdims=True)
            for den in (96,384,1536):
                T = np.rint(den*Y).astype(np.int64)
                T[:,-1] = -T[:,:3].sum(axis=1)
                G = T@T.T
                Q = fromgram(Ap,G,den*den)
                H = Q.cumsum(axis=0).cumsum(axis=1)
                d = H.diagonal()
                if min(d)>=0 and ((H>=0)|((9*H)**2<=d[:,None]*d)).all():
                    Q0 = np.empty_like(Q)
                    Q0[np.ix_(p,p)] = Q
                    stats["certificates fitted"] += 1
                    return Q0
    return None

def run(mask,limit):
    start = time.monotonic()
    A = np.zeros((t,t),dtype=np.int64)
    A[I,J] = A[J,I] = [(mask>>k)&1 for k in range(len(I))]
    roots,B = build(A)
    orders,mults = missed(A,B)
    initial = int(mults.sum())
    pr = code[np.bitwise_or.accumulate(1<<orders,axis=1)]
    pairs = (pr[:,ii]+pr[:,jj]).astype(np.int32)
    live = np.ones(len(orders),dtype=bool)
    stats = Counter()
    for k in rng.permutation(len(orders)):
        if time.monotonic()-start>limit:
            break
        if not live[k]:
            continue
        Q = train(A,roots,orders[k],stats)
        if Q is not None:
            good = compatible(Q[None,:,:])[:,0]
            cut = np.flatnonzero(live)
            hit = good[pairs[cut]].all(axis=1)
            assert hit[np.searchsorted(cut,k)]
            live[cut[hit]] = False
        else:
            stats["target orders without fitted certificate"] += 1
    remaining = int(mults[live].sum())
    print(hex(mask),"of",factorial(t),"chambers:",
          "initial certificates",factorial(t)-initial,
          "additionally certified by targeted rational Grams",initial-remaining,
          "still open",remaining,dict(stats),"sample open",orders[live][:2].tolist(),
          "seconds",round(time.monotonic()-start,1),flush=True)

for m in (0xf77f8db76ef,0x16fff89af7af,0xf7ff8d376ef,0x1ceff8db76ef):
    run(m,61)
```
