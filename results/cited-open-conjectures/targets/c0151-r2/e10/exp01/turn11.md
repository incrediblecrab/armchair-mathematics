```python
import os
for var in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[var] = "1"

import time
from collections import Counter
from itertools import combinations, product
from math import factorial
import networkx as nx
import numpy as np
from scipy.optimize import minimize

t = 10
N = 1 << t
I,J = np.triu_indices(t,1)
ip,jp = np.triu_indices(t)
E = list(zip(I.tolist(),J.tolist()))
inc = ((np.arange(N)[:,None] >> np.arange(t)) & 1).astype(np.int64)
three = 3**np.arange(t)
code = (inc@three).tolist()
L = R = np.zeros(1,dtype=int)
levels = []
for k in range(t):
    levels.append((L,R))
    L,R = np.r_[L,L,L+(1<<k)],np.r_[R,R+(1<<k),R+(1<<k)]
prefix = np.tril(np.ones((t,t)))
unit = 12*np.eye(4,dtype=np.int64)

def small(Q):
    Q = Q//int(np.gcd.reduce(np.abs(Q.ravel())))
    sh = 15-int(np.abs(Q).max()).bit_length()
    Q = Q<<sh if sh>=0 else Q>>(-sh)
    assert int(np.abs(Q).max()) <= 32768
    return Q

def gram(A,G,d):
    assert int(np.abs(G).max()+d) < 10**8
    return small(9*d*d-16*np.maximum(G*G,(d*A+G)**2))

def build(A):
    def color(col):
        i = len(col)
        return i==t or any(
            all(not A[i,j] or col[j]!=c for j in range(i)) and color(col+[c])
            for c in range(min(5,2+max(col,default=-1))))
    assert color([])
    qs,roots = {},[]
    def add(Q):
        qs[Q.tobytes()] = Q
    add(small(45-64*A))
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
            add(gram(A,X@X.T,144))
        X = np.array([s[-1] for s in choices])-3
        roots.append((K,sizes,X/12))
        for a,b in product((1,2,3,4),(1,2,3,4,5,6)):
            c = np.select([sizes==2,sizes==3],[a,b],default=2)
            Y = X*c[:,None]
            add(gram(A,Y@Y.T,576))
    rng = np.random.default_rng(4113)
    def spectral(w):
        u = np.sqrt(w)
        e,V = np.linalg.eigh(A*u[:,None]*u)
        H = np.rint(48*V*np.sqrt(np.maximum(-e,0))/u[:,None]).astype(np.int64)
        add(gram(A,H@H.T,48**2))
    for beta in (0,1,3,5):
        for j in range(1 if beta==0 else 25):
            spectral(np.exp(rng.uniform(-beta,0,t)))
    for h in inc[1:]:
        if 64*(h@A@h)>45*h.sum()**2:
            for light in (1/8,1/64):
                spectral(light+(1-light)*h)
    return roots,np.array(list(qs.values()))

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
    store = np.zeros((3**t,(len(B)+7)//8),dtype=np.uint8)
    for j in range(0,len(B),16):
        ch = B[j:j+16]
        store[:,j//8:(j+len(ch)+7)//8] = np.packbits(
            compatible(ch),axis=1,bitorder="little")
    good = [int.from_bytes(row,"little") for row in store]
    tail = good.copy()
    free = [0]*N
    for T in range(N-1,-1,-1):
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
    G = nx.from_numpy_array(A)
    aut = [tuple(p[i] for i in range(t)) for p in
           nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    orders,mults = [],[]
    def visit(T,chain,order,avail,stab,mult):
        f = avail & free[T]
        for c in chain:
            if not f:
                break
            f &= tail[c+code[T]]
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
            c = code[U]
            b = avail & good[2*c] & good[c+code[-1]]
            for a in chain:
                if not b:
                    break
                b &= good[c+a]
            visit(U,chain+(c,),order+(i,),b,[p for p in stab if p[i]==i],mult*len(orbit))
    visit(0,(),(),good[2*code[-1]],aut,1)
    return np.array(orders,dtype=int).reshape(-1,t),np.array(mults,dtype=int)

def train(A,roots,p):
    Ap = A[np.ix_(p,p)]
    V = prefix/np.arange(1,t+1)[:,None]
    def deficits(Y):
        G = Y@Y.T
        Z = G+Ap*(G>=-.5)
        H = V @ (.5625-Z*Z) @ V.T
        r = np.sqrt(np.maximum(H.diagonal(),0))
        return H+r[:,None]*r/9,Z,r
    starts = []
    for K,sizes,Y in roots:
        for u in (1,2):
            Z = Y[p]*np.where(sizes[p]==1,1,u)[:,None]
            F = np.minimum(deficits(Z)[0],0)
            starts.append((float((F*F).sum()),K,sizes,Z))
    starts.sort(key=lambda z:z[0])
    for release in (False,True):
        tried = set()
        for _,K,sizes,Y0 in starts:
            if K in tried:
                continue
            if len(tried)>=4:
                break
            tried.add(K)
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
                D[np.diag_indices(t)] += (2*F@r)*np.where(
                    r>1e-6,1/(9*np.maximum(r,1e-6)),0)
                dG = (-2*Z)*(V.T@D@V)
                g = ((dG+dG.T)@Y)[active]
                return 100*float((F*F).sum()),100*(g-g.mean(axis=1,keepdims=True)).ravel()
            res = minimize(fg,Y0[active].ravel(),jac=True,method="L-BFGS-B",
                           options={"maxiter":100,"ftol":1e-14,"gtol":1e-9})
            X = res.x.reshape(-1,4)
            Y = Y0.copy()
            Y[active] = X-X.mean(axis=1,keepdims=True)
            for den in (96,384,1536):
                T = np.rint(den*Y).astype(np.int64)
                T[:,-1] = -T[:,:3].sum(axis=1)
                Q = gram(Ap,T@T.T,den**2)
                H = Q.cumsum(axis=0).cumsum(axis=1)
                d = H.diagonal()
                if min(d)>=0 and ((H>=0)|((9*H)**2<=d[:,None]*d)).all():
                    Q0 = np.empty_like(Q)
                    Q0[np.ix_(p,p)] = Q
                    return Q0
    return None

def exact_psd_lower(Q):
    d = Q.diagonal()
    if min(d)<0:
        return False
    B = np.minimum(Q,0)
    active = np.flatnonzero((B<0).any(axis=1))
    H = B[np.ix_(active,active)].tolist()
    for j,k in enumerate(active):
        H[j][j] = int(d[k])
    den = 1
    while H:
        a = H[0][0]
        if a<0 or (a==0 and any(H[0][1:])):
            return False
        if a==0:
            H = [r[1:] for r in H[1:]]
        else:
            T = [[a*H[i][j]-H[i][0]*H[0][j]
                  for j in range(1,len(H))] for i in range(1,len(H))]
            assert all(x%den==0 for row in T for x in row)
            H = [[x//den for x in row] for row in T]
            den = a
    return True

def refine(B,V,depth,budget,stats):
    stats["nodes"] += 1
    stats["max depth"] = max(stats["max depth"],depth)
    budget[0] -= 1
    D = B.diagonal(axis1=1,axis2=2)
    O = B[:,I,J]
    diagok = (D>=0).all(axis=1)
    neg = np.minimum(O,0)
    deg = (B<0).sum(axis=2)
    pairbad = neg**2*(deg[:,I]*deg[:,J]) > np.maximum(D[:,I],0)*np.maximum(D[:,J],0)
    if (diagok & ~pairbad.any(axis=1)).any():
        stats["degree PSD"] += 1
        return True
    merit = (pairbad.sum(axis=1)+16*(D<0).sum(axis=1)
             + np.maximum(-O.min(axis=1),0)/(8*16384))
    for j in np.argsort(merit)[:15]:
        if diagok[j] and exact_psd_lower(B[j]):
            stats["Bareiss PSD"] += 1
            return True
    if depth>=13 or budget[0]<=0:
        return False

    # Compare every bisection. The matrix of a child is rounded down
    # componentwise, so no numerical decision can certify a cone.
    bad = ((D[:,I]<0)|(D[:,J]<0)|((9*neg)**2>D[:,I]*D[:,J]))
    tot = bad.sum(axis=1)
    incident = np.zeros_like(D)
    for k,(i,j) in enumerate(E):
        incident[:,i] += bad[:,k]
        incident[:,j] += bad[:,k]
    omit = tot[:,None]-incident
    best = None
    directions = V/V.sum(axis=1,keepdims=True)
    for k,(i,j) in enumerate(E):
        row = (B[:,i,:]+B[:,j,:])//2
        cen = (D[:,i]+2*O[:,k]+D[:,j])//4
        fail = ((D<0)|(cen[:,None]<0)|
                ((9*np.minimum(row,0))**2>cen[:,None]*D))
        count = fail.sum(axis=1)
        h = int((omit[:,i]+count-fail[:,i]).min())
        z = int((omit[:,j]+count-fail[:,j]).min())
        if h==0 and z==0:
            stats["two child certificates"] += 1
            return True
        score = (int(h>0)+int(z>0),max(h,z),h+z,
                 -float(((directions[i]-directions[j])**2).sum()))
        if best is None or score<best[0]:
            best = score,i,j,h,z,row,cen
    _,i,j,h,z,row,cen = best
    for k,falsepairs in ((i,h),(j,z)):
        if not falsepairs:
            continue
        H = B.copy()
        H[:,k,:] = H[:,:,k] = row
        H[:,k,k] = cen
        W = V.copy()
        W[k] = (V[i]+V[j])/2
        if not refine(H,W,depth+1,budget,stats):
            return False
    return True

def run(mask):
    clock = time.monotonic()
    A = np.zeros((t,t),dtype=np.int64)
    A[I,J] = A[J,I] = [(mask>>k)&1 for k in range(len(I))]
    roots,B = build(A)
    orders,mults = missed(A,B)
    pr = np.array(code)[np.bitwise_or.accumulate(1<<orders,axis=1)]
    pairs = (pr[:,ip]+pr[:,jp]).astype(np.int32)
    live = np.ones(len(orders),dtype=bool)
    new = []
    for k in np.random.default_rng(90731).permutation(len(orders)):
        if not live[k]:
            continue
        Q = train(A,roots,orders[k])
        if Q is not None:
            good = compatible(Q[None])[:,0]
            cut = np.flatnonzero(live)
            hit = good[pairs[cut]].all(axis=1)
            assert hit[np.searchsorted(cut,k)]
            live[cut[hit]] = False
            new.append(Q)
    before = int(mults[live].sum())
    if new:
        B = np.concatenate((B,np.array(new)))
    stats = Counter()
    for k in np.flatnonzero(live):
        if time.monotonic()-clock>64:
            break
        p = orders[k]
        H = B[:,p][:,:,p].cumsum(axis=1).cumsum(axis=2)
        assert np.abs(H).max() <= 32768*t*t
        if refine(H,prefix,0,[38],stats):
            live[k] = False
    remaining = int(mults[live].sum())
    print(hex(mask),"of",factorial(t),"unbounded weight-order chambers:",
          "initial",factorial(t)-int(mults.sum()),"fitted",int(mults.sum())-before,
          "joint pool/subdivision",before-remaining,"still open",remaining,
          "refinement",dict(stats),"sample open",orders[live][:4].tolist(),
          "seconds",round(time.monotonic()-clock,2),flush=True)

for m in (0xf77f8db76ef,0x16fff89af7af,0xf7ff8d376ef,0x1ceff8db76ef):
    run(m)
```
