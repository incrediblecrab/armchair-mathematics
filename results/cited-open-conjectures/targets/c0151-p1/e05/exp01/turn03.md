```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import time
from itertools import combinations
from collections import Counter
import numpy as np
import sympy as sp

# Reverse the PSD test: one negative-part Gram matrix gives an exact upper
# bound simultaneously for all witnesses and many edge additions/deletions.
def from_rows(rows):
    A = np.zeros((len(rows), len(rows)), dtype=np.int64)
    for i, row in enumerate(rows):
        for j in row:
            A[i,j] = A[j,i] = 1
    return A

def compress(A, w):
    groups = {}
    for i, row in enumerate(A):
        groups.setdefault(tuple(row), []).append(i)
    g = list(groups.values())
    ids = [s[0] for s in g]
    return A[np.ix_(ids,ids)], np.array([sum(w[i] for i in s) for s in g]), g

freeA = from_rows([
    [3,4,5,6,8,14,17], [2,3,4,5,6,14,17], [4,5,8],
    [6,7,8,9,10,11,12,13,14,15,16,18,19],
    [6,7,8,9,10,11,12,13,14,15,16,18,19],
    [6,7,8,9,10,11,12,13,15,16,18,19],
    [7,9,10,11,12,13,15,16,17,18,19], [8,17],
    [9,10,11,12,13,15,16,17,18,19], [14,17], [14,17], [14,17],
    [14,17], [14,17], [15,16,17,18,19], [17], [17], [18,19], [], []])
freew = [83,1,1,1,6,123,45,1,91,7,2,1,1,17,1,1,15,1,1,1]
capA = from_rows([
    [1,2,3,5,7,8,9,11,13,15,16,17], [4,6,8,9,10,11,12,13,14,17],
    [4,6,8,9,10,11,12,13,14,17], [4,6,7,10,12,14,17],
    [5,7,8,9,11,13,15,16,17], [6,8,9,10,11,12,13,14,17],
    [7,8,9,11,13,15,16,17], [8,9,10,11,12,13,14], [10,12,14,15,16],
    [10,12,14,15,16], [11,13,15,16,17], [12,14,15,16],
    [13,15,16,17], [14,15,16], [15,16,17], [17], [17], []])
capw = [7,21,1,1,12,36,8,1,37,21,17,6,38,18,39,37,23,37]
instances = []
for name,A,w,P in [('free',freeA,freew,106368),('capped',capA,capw,86162)]:
    A,w,g = compress(A,w)
    assert int(w@A@w) == P
    print(name, "compressed groups",g,"weights",w.tolist(),flush=True)
    instances.append((name,A,w))

def threecolor(A):
    adj = [list(map(int,np.flatnonzero(row))) for row in A]
    c = [-1]*len(A)
    def rec():
        U = [i for i in range(len(A)) if c[i]<0]
        if not U:
            return True
        used = {i:{c[j] for j in adj[i] if c[j]>=0} for i in U}
        i = max(U,key=lambda j:(len(used[j]),len(adj[j])))
        for v in range(min(2,max(c)+1)+1):
            if v not in used[i]:
                c[i]=v
                if rec():
                    return True
                c[i]=-1
        return False
    return rec()

def minimal_pin(A):
    assert not threecolor(A)
    P = A.copy()
    for i,j in combinations(range(len(A)),2):
        if P[i,j]:
            P[i,j]=P[j,i]=0
            if threecolor(P):
                P[i,j]=P[j,i]=1
    return P

stop_all = time.monotonic()+229
def sweep(A,w,pin,seconds):
    k,n = len(w),int(sum(w))
    E = list(combinations(range(k),2))
    eid = {e:i for i,e in enumerate(E)}
    I,J = np.array(E).T
    Q = np.array([[eid[e] for e in combinations(q,2)]
                  for q in combinations(range(k),4)])
    p = pin[I,J].astype(bool)
    state = np.where(p,1,-1)
    stack = [state]
    ctr = Counter()
    ww = w[I]*w[J]
    d = np.sqrt(w)
    scale = 64
    den = scale**4
    limit = min(time.monotonic()+seconds,stop_all)
    threshold = 4*n*n*den//9
    inf = 2**59

    def matrix(x):
        U = np.zeros((k,k),dtype=x.dtype)
        U[I,J]=U[J,I]=x
        return U

    def gram_bound(x,yes,unk,live):
        M = matrix(x)
        l,U = np.linalg.eigh(d[:,None]*M*d)
        neg = l<0
        T = np.rint(scale*(U[:,neg]*np.sqrt(-l[neg])/d[:,None])).astype(np.int64)
        K = T@T.T
        # The unrounded row norms squared are <= ||B||/min(w) <= n.
        # Check all subsequent integer arithmetic fits before using int64.
        kmax = int(np.abs(K).max())
        assert n*n*(kmax*kmax+den+2*scale**2*kmax)<2**60
        h = int(w@(K*K)@w)
        c = 2*ww*(den+2*scale**2*K[I,J])
        rem = np.where(unk,np.maximum(c,0),inf)
        ub = h+int(c[yes].sum())+int(rem[unk].sum())
        if ub<=threshold or not len(live):
            return ub
        # Exact dual: each live four-clique loses at least one free edge.
        # Charge a loss only up to the remaining positive gain on each edge.
        mins = rem[live].min(axis=1)
        idx = np.flatnonzero(mins>0)
        for t in idx[np.argsort(-mins[idx])]:
            ids = live[t][unk[live[t]]]
            cost = int(rem[ids].min())
            if cost:
                ub -= cost
                if ub<=threshold:
                    break
                rem[ids] -= cost
        return ub

    while stack and time.monotonic()<limit:
        s = stack.pop()
        ctr['nodes']+=1
        yq = (s[Q]==1).sum(axis=1)
        if np.any(yq==6):
            ctr['forbidden']+=1
            continue
        implied = Q[yq==5]
        if implied.size:
            s[implied[s[implied]==-1]]=0
        yes,unk = s==1,s==-1
        live = Q[np.all(s[Q]!=0,axis=1)]
        assert not len(live) or np.all(unk[live].any(axis=1))
        if 9*int(2*ww[s!=0].sum())<=4*n*n:
            ctr['trace boxes']+=1
            continue
        if not p.any() and threecolor(matrix((s!=0).astype(int))):
            ctr['3-colorable boxes']+=1
            continue
        for frac in (.65,1.0,.2):
            x = yes.astype(float)+frac*unk
            if gram_bound(x,yes,unk,live)<=threshold:
                ctr['negative Gram boxes']+=1
                break
        else:
            ids = np.flatnonzero(unk)
            if not len(ids):
                G = matrix(yes.astype(int))
                poly = sp.Matrix((G*w).tolist()).charpoly().as_poly()
                for prec in (10,25,60):
                    roots = poly.intervals(eps=sp.Rational(1,10**prec))
                    lo = sum(m*max(a,0)**2 for (a,b),m in roots)
                    hi = sum(m*max(b,0)**2 for (a,b),m in roots)
                    if 9*hi<=4*n*n:
                        ctr['exact spectral leaves']+=1
                        break
                    if 9*lo>4*n*n:
                        val,U=np.linalg.eigh(d[:,None]*G*d)
                        F=U[:,val>0]*np.sqrt(val[val>0])/d[:,None]
                        for power in (12,20,30,40):
                            V=np.rint(2**power*F).astype(np.int64).astype(object)
                            K=V@V.T
                            L,H=int(w@(G*K)@w),int(w@(K*K)@w)
                            if L>0 and 9*L*L>4*n*n*H:
                                tri=next(q for q in combinations(range(k),3)
                                         if all(G[e] for e in combinations(q,2)))
                                print("CROSSING",w.tolist(),[E[i] for i in np.flatnonzero(yes)],
                                      tri,"max four-set edge count",int(yes[Q].sum(axis=1).max()),
                                      "V,L,H,n",V.tolist(),L,H,n,flush=True)
                                raise SystemExit
                        raise RuntimeError(("spectral crossing",w.tolist(),G.tolist(),lo))
                else:
                    raise RuntimeError(("unresolved leaf",w.tolist(),G.tolist()))
                continue
            # Resolve heavy edges first; live nearly-forced four-sets break ties.
            score = ww.astype(float).copy()
            if len(live):
                sz = unk[live].sum(axis=1)
                pres = np.bincount(live.ravel(),weights=np.repeat(1/sz**2,6),
                                   minlength=len(E))
                score *= 1+.08*pres
            j = ids[np.argmax(score[ids])]
            other=s.copy()
            other[j]=0
            s[j]=1
            stack.extend((other,s))
    return not stack,dict(ctr),len(stack)

# Pinned sweeps permit every edge outside one critical subgraph to move.
# Unpinned sweeps permit ALL labeled K4-free cell graphs at these weights.
jobs=[]
for name,A,w in instances:
    P=minimal_pin(A)
    print(name,"critical pin",[(i,j) for i,j in combinations(range(len(w)),2)
                              if P[i,j]],flush=True)
    jobs.append((name+" critical",A,w,P,32))
for name,A,w in instances:
    jobs.append((name+" unrestricted",A,w,np.zeros_like(A),62))
for name,A,w in instances:
    jobs.append((name+" uniform critical",A,np.ones_like(w),minimal_pin(A),18))
    jobs.append((name+" intermediate critical",A,1+w//8,minimal_pin(A),18))
for label,A,w,pin,seconds in jobs:
    if time.monotonic()>=stop_all:
        break
    done,ct,left=sweep(A,w,pin,seconds)
    print(label,"n",int(sum(w)),"free binary edges",len(w)*(len(w)-1)//2-int(pin.sum()//2),
          "exhausted",done,"counts",ct,"unexplored boxes",left,flush=True)
```
