```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
from itertools import combinations
from collections import Counter
import networkx as nx
import numpy as np
import sympy as sp

# Obtain the sharp finite-ratio maximum, not merely a bound below 9/16.
# Every feasible 11-type edge mask is contained in a saturated survivor.
# For fixed bags, branch on edge deletions only when a rational PSD
# certificate cannot prune every completion of the partial edge mask.
masks = [int(s,16) for s in """
7d6fff868dcdf7 7bebf784cbef5f 7b8fff86cdcdf7 7badff86cdadf7 377ffbc748ef6f
555fff84ebef6f 7cf6ff868dedf7 7cf7ff86cdadb7 779fbf86c9eeef 77b7ff86cdac77
73b7ff86cdad77 7795ff86cdedf7 739ffb86cdedef 3fdbffc74ced77 4fd7ffc74cedf7
7758ff86ededf7 5d7cffc66dedf7 5bddfb86cdeddf 3ddefb86cdeddf 757efb86cdeddf
67fdfb86c9eedf 3ddff786cdadef 77bdfb86c9eedf 7cfffb8689eeef 5bfefb84cbef5f
3dfef7868dedef 3dbeff86cdadaf 77bffb86cdacef 73bffb86cdadef 7cdffb86c9eeef
39beff86cdadef 339fff86cdedef 79eff786c9eedf 3afffbc74ced6f 3fdfdfc74ced6f
3d9fffc74ced6f 77b7ffc669eeaf 3bafffc669efaf 597effc66dedef 4b5fffc74cedef
6cfdffc66dedaf 1fb7ef86cdadbf 5bfbfb84cbef5f 3fdbffc74ced1f 2fdbffc74ced9f
3bdbffc74ced5f 6cfffbc66dedaf 3d5cff86ededef 1abfffc669efaf 3dbeffc66dedaf
2ddeffc66dedef
""".split()]
t = 11
I,J = np.triu_indices(t,1)
E = list(zip(I.tolist(),J.tolist()))
inc = ((np.arange(1<<t)[:,None]>>np.arange(t))&1).astype(np.int64)
def unpack(t,m):
    A = np.zeros((t,t),dtype=np.int64)
    for k,(i,j) in enumerate(combinations(range(t),2)):
        A[i,j] = A[j,i] = m>>k&1
    return A
def pack(A):
    return sum(int(A[i,j])<<k for k,(i,j) in enumerate(E))

reps = [unpack(t,m) for m in masks]
clones = []
for m in (0xf7ff8d376ef,0x16fff89af7af,0xf77f8db76ef,0x1ceff8db76ef,
          0x6fffcebb66f,0xfffb8d35ebf):
    A = unpack(10,m)
    for i in range(10):
        p = list(range(10))+[i]
        B = A[np.ix_(p,p)]
        g = nx.from_numpy_array(B)
        if not any(nx.is_isomorphic(g,g0) for g0 in clones):
            clones.append(g)
            reps.append(B)
assert len(reps)==83

def admissible(A):
    adj = A@(1<<np.arange(t))
    d = np.zeros(1<<t,dtype=np.int8)
    for j in range(t):
        k = 1<<j
        d[k:2*k] = np.maximum(d[:k],1+d[np.arange(k)&int(adj[j])])
    return d[-1]==4 and not any(np.any((d<=k)&(d[::-1]<=4-k)) for k in (1,2))

def color(A,k,cs=()):
    i = len(cs)
    return i==t or any(all(c!=cs[j] or not A[i,j] for j in range(i)) and color(A,k,cs+(c,))
                       for c in range(min(k,max(cs,default=-1)+2)))
chi = []
for A in reps:
    assert admissible(A)
    chi.append(next(k for k in range(5,8) if color(A,k)))

P = 10**9
def exact(A,w):
    n = int(w.sum())
    z = sp.Matrix((A*w).tolist()).charpoly().as_poly().intervals(eps=sp.Rational(1,10**16))
    assert sum(m for _,m in z)==t
    pos = [(a,b,m) for (a,b),m in z if b>0]
    assert all(a>=0 for a,b,m in pos)
    return (sum(m*a*a for a,b,m in pos)/n**2, sum(m*b*b for a,b,m in pos)/n**2,
            [(int(sp.floor(a*10**10)),int(sp.ceiling(b*10**10)),m) for a,b,m in pos])

def proposal(A,W,den):
    u = np.sqrt(W)
    e,V = np.linalg.eigh(u[:,:,None]*A*u[:,None,:])
    H = np.rint(den*V*np.sqrt(np.maximum(-e,0))[:,None,:]/u[:,:,None]).astype(np.int64)
    G = H @ H.transpose(0,2,1)
    assert int(np.abs(G).max())+den**2 < 2**30
    return G

def run(k,deadline):
    W = 1+(k-1)*(inc if k!=1 else inc[:1])
    ns = W.sum(axis=1)
    u = np.sqrt(W)
    best = None
    for j,A in enumerate(reps):
        e = np.linalg.eigvalsh(A*u[:,:,None]*u[:,None,:])
        z = (np.maximum(e,0)**2).sum(axis=1)/ns**2
        a = int(np.argmax(z))
        if best is None or z[a]>best[0]:
            best = z[a],j,a
    _,j,a = best
    l0,u0,pos = exact(reps[j],W[a])
    floor = int(sp.floor(l0*P))
    record = (l0,u0,pack(reps[j]),W[a].copy(),pos)
    upper = u0
    stats = Counter()
    budget = 180000
    Qscale = 1<<20
    ceil = lambda a,b: -((-a)//b)
    threshold = np.array([ceil(floor*Qscale*int(n)**2,P) for n in ns],dtype=np.int64)

    def visit(A,w,optional):
        nonlocal record,upper,budget
        budget -= 1
        if budget<0 or time.monotonic()>deadline:
            raise TimeoutError
        stats["branch nodes"] += 1
        n = int(w.sum())
        den = 8192
        G = proposal(A,w[None],den)[0].astype(object)
        # Compare using Python integers; enumerate deletions only among
        # optional present edges. Two cases form an exhaustive disjunction.
        R = (G+den**2*A)**2
        T = int(w.astype(object) @ R @ w.astype(object))
        delta = [2*int(w[i])*int(w[j])*int(G[i,j]**2-R[i,j]) for i,j in optional]
        gain = sum(max(0,x) for x in delta)
        crit = floor*n*n*den**4
        if (T+gain)*P<crit:
            return
        if not admissible(A):
            stats["coloring prunes"] += 1
            return
        if not delta or (T+(gain if max(delta)>=0 else max(delta)))*P<crit:
            stats["isolated"] += 1
            l,r,pos = exact(A,w)
            upper = max(upper,r)
            if l>record[0]:
                record = l,r,pack(A),w.copy(),pos
            return
        idx = int(max(range(len(delta)),key=delta.__getitem__))
        edge = optional[idx]
        left = optional[:idx]+optional[idx+1:]
        visit(A,w,left)
        B = A.copy()
        i,j = edge
        B[i,j] = B[j,i] = 0
        visit(B,w,left)

    try:
        for A,c in zip(reps,chi):
            density = ((W@A)*W).sum(axis=1)
            live = np.flatnonzero(P*(c-1)*density>=floor*c*ns**2)
            stats["density prunes"] += len(W)-len(live)
            for s in range(0,len(live),128):
                ids = live[s:s+128]
                w = W[ids]
                den = 256
                G = proposal(A,w,den)
                R = np.maximum(G**2,(G+den**2*A)**2)
                fac = den**4//Qscale
                R = -((-R)//fac)
                assert int(R.max())*int(w.sum(axis=1).max())**2<2**62
                bound = ((w[:,None,:]@R)[:,0,:]*w).sum(axis=1)
                bad = ids[bound>=threshold[ids]]
                stats["envelope Gram prunes"] += len(ids)-len(bad)
                for b in bad:
                    visit(A,W[b],[(i,j) for i,j in E if A[i,j]])
        l,r,m,w,pos = record
        print("EXHAUSTIVE k",k,"subgraphs of all 83 saturated envelopes;",
              "envelope-weight assignments",len(reps)*len(W),
              "global max s+/n² endpoints /1e9",int(sp.floor(l*P)),int(sp.ceiling(upper*P)),
              "best mask",hex(m),"weights",w.tolist(),"n",int(w.sum()),
              "positive roots endpoints /1e10 with multiplicities",pos,
              "counts",dict(stats),flush=True)
    except TimeoutError:
        print("PARTIAL k",k,"certified lower bound only",floor,"/1e9",
              "counts",dict(stats),flush=True)
        return False
    return True

deadline = time.monotonic()+253
for k in (1,2,4,8,16,64):
    if time.monotonic()>deadline-10 or not run(k,deadline):
        break
```
