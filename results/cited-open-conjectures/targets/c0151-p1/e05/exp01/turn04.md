```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations
from collections import Counter
from functools import lru_cache
import numpy as np
import sympy as sp

def instance(rows, weights, expected_P):
    k = len(rows)
    A = np.zeros((k,k), dtype=np.int64)
    for i,row in enumerate(rows):
        for j in row:
            assert i < j
            A[i,j] = A[j,i] = 1
    w = np.array(weights, dtype=np.int64)
    assert int(w@A@w) == expected_P, (int(w@A@w), expected_P)
    groups = {}
    for i,row in enumerate(A):
        groups.setdefault(tuple(row), []).append(i)
    g = list(groups.values())
    ids = [s[0] for s in g]
    B = A[np.ix_(ids,ids)]
    z = np.array([sum(w[i] for i in s) for s in g], dtype=np.int64)
    assert int(z@B@z) == expected_P
    return B,z,g

# Edge (5,14) is present in output 2. Omitting it changed the trace by 246.
free = instance([
    [3,4,5,6,8,14,17], [2,3,4,5,6,14,17], [4,5,8],
    [6,7,8,9,10,11,12,13,14,15,16,18,19],
    [6,7,8,9,10,11,12,13,14,15,16,18,19],
    [6,7,8,9,10,11,12,13,14,15,16,18,19],
    [7,9,10,11,12,13,15,16,17,18,19], [8,17],
    [9,10,11,12,13,15,16,17,18,19], [14,17], [14,17], [14,17],
    [14,17], [14,17], [15,16,17,18,19], [17], [17], [18,19], [], []],
    [83,1,1,1,6,123,45,1,91,7,2,1,1,17,1,1,15,1,1,1],106368)
cap = instance([
    [1,2,3,5,7,8,9,11,13,15,16,17], [4,6,8,9,10,11,12,13,14,17],
    [4,6,8,9,10,11,12,13,14,17], [4,6,7,10,12,14,17],
    [5,7,8,9,11,13,15,16,17], [6,8,9,10,11,12,13,14,17],
    [7,8,9,11,13,15,16,17], [8,9,10,11,12,13,14], [10,12,14,15,16],
    [10,12,14,15,16], [11,13,15,16,17], [12,14,15,16],
    [13,15,16,17], [14,15,16], [15,16,17], [17], [17], []],
    [7,21,1,1,12,36,8,1,37,21,17,6,38,18,39,37,23,37],86162)

def color3(A):
    nbr = [tuple(map(int,np.flatnonzero(row))) for row in A]
    c = [-1]*len(A)
    def visit():
        todo = [i for i in range(len(A)) if c[i]<0]
        if not todo:
            return True
        used = {i:{c[j] for j in nbr[i] if c[j]>=0} for i in todo}
        i = max(todo,key=lambda j:(len(used[j]),len(nbr[j])))
        for v in range(min(2,max(c)+1)+1):
            if v not in used[i]:
                c[i]=v
                if visit():
                    return True
                c[i]=-1
        return False
    return visit()

def minimal_pin(A):
    assert not color3(A)
    P=A.copy()
    for i,j in combinations(range(len(A)),2):
        if P[i,j]:
            P[i,j]=P[j,i]=0
            if color3(P):
                P[i,j]=P[j,i]=1
    assert not color3(P)
    return P

def edgelist(A):
    return [e for e in combinations(range(len(A)),2) if A[e]]

deadline=time.monotonic()+226
def sweep(w,pin,seconds):
    k,n=len(w),int(w.sum())
    E=list(combinations(range(k),2))
    eid={e:t for t,e in enumerate(E)}
    I,J=np.array(E).T
    Q=np.array([[eid[e] for e in combinations(S,2)]
                for S in combinations(range(k),4)])
    m=len(E)
    full=(1<<k)-1
    subsets=np.arange(full+1)
    bits=((subsets[:,None]>>np.arange(k))&1)
    # Exact maximum-weight 3-colorable induced subgraph of the upper graph
    # isn't needed: any explicitly found 3-colorable induced subset suffices.
    mass=bits@w
    droporder=[int(s) for s in np.argsort(mass,kind="stable")
               if int(s).bit_count()<=2 and s!=0]
    ww=w[I]*w[J]
    d=np.sqrt(w)
    scale=64
    den=scale**4
    threshold=4*n*n*den//9
    inf=2**60
    pinmask=pin[I,J].astype(bool)
    definitely_non3=not color3(pin)
    ctr=Counter()
    limit=min(deadline,time.monotonic()+seconds)

    def matrix(x):
        G=np.zeros((k,k),dtype=x.dtype)
        G[I,J]=G[J,I]=x
        return G

    @lru_cache(maxsize=16384)
    def color_by_rows(rowbits):
        adj=np.array([[(v>>j)&1 for j in range(len(rowbits))]
                      for v in rowbits],dtype=np.int64)
        return color3(adj)

    def color_test(G,s):
        keep=np.flatnonzero(bits[full^s])
        U=G[np.ix_(keep,keep)]
        return color_by_rows(tuple(map(int,U@(1<<np.arange(len(keep))))))

    def gram_bound(yes,unk,live,f):
        l,U=np.linalg.eigh(d[:,None]*matrix(yes+f*unk)*d)
        neg=l<0
        T=np.rint(scale*(U[:,neg]*np.sqrt(-l[neg])/d[:,None])).astype(np.int64)
        K=T@T.T
        kmax=int(np.abs(K).max())
        assert n*n*(kmax*kmax+den+2*scale**2*kmax)<2**60
        h=int(w@(K*K)@w)
        c=2*ww*(den+2*scale**2*K[I,J])
        # ||A+TT'/scale^2||_F^2 >= s+ for the full blown-up matrices.
        rem=np.where(unk,np.maximum(c,0),inf)
        ub=h+int(c[yes].sum())+int(rem[unk].sum())
        if ub<=threshold or not len(live):
            return ub
        mins=rem[live].min(axis=1)
        for t in np.argsort(-mins):
            if mins[t]==0:
                break
            ids=live[t][unk[live[t]]]
            cost=int(rem[ids].min())
            if cost:
                ub-=cost
                if ub<=threshold:
                    break
                rem[ids]-=cost
        return ub

    def exact_leaf(yes):
        G=matrix(yes.astype(np.int64))
        if color3(G):
            ctr["3-colorable leaves"]+=1
            return
        pp=sp.Matrix((G*w).tolist()).charpoly().as_poly()
        for prec in (10,30,70):
            rr=pp.intervals(eps=sp.Rational(1,10**prec))
            lo=sum(mult*max(a,0)**2 for (a,b),mult in rr)
            hi=sum(mult*max(b,0)**2 for (a,b),mult in rr)
            if 9*hi<=4*n*n:
                ctr["root-isolated leaves"]+=1
                return
            if 9*lo>4*n*n:
                l,U=np.linalg.eigh(d[:,None]*G*d)
                F=U[:,l>0]*np.sqrt(l[l>0])/d[:,None]
                for power in (12,20,30,40):
                    V=np.rint(2**power*F).astype(np.int64).astype(object)
                    K=V@V.T
                    L,H=int(w@(G*K)@w),int(w@(K*K)@w)
                    if L>0 and 9*L*L>4*n*n*H:
                        tri=next(S for S in combinations(range(k),3)
                                 if all(G[e] for e in combinations(S,2)))
                        print("CROSSING",w.tolist(),edgelist(G),tri,
                              "max four-set edge count",int(yes[Q].sum(axis=1).max()),
                              "integer V,L,H,n",V.tolist(),L,H,n,flush=True)
                        raise SystemExit
                raise RuntimeError(("exact root crossing",w.tolist(),edgelist(G),lo))
        raise RuntimeError(("unresolved leaf",w.tolist(),edgelist(G)))

    stack=[np.where(pinmask,1,-1)]
    while stack and time.monotonic()<limit:
        s=stack.pop()
        ctr["nodes"]+=1
        yq=(s[Q]==1).sum(axis=1)
        if np.any(yq==6):
            ctr["forbidden"]+=1
            continue
        implied=Q[yq==5]
        if implied.size:
            s[implied[s[implied]==-1]]=0
        yes,unk=s==1,s==-1
        avail=s!=0
        P=2*int(ww[avail].sum())
        if 9*P<=4*n*n:
            ctr["trace boxes"]+=1
            continue
        G=matrix(avail.astype(np.int64))
        if not definitely_non3 and color_test(G,0):
            ctr["3-colorable boxes"]+=1
            continue
        # Interlacing on 3-colorable H gives s+ <= 2m-2m(H)/3.
        # This upper expression is nondecreasing in EVERY edge indicator.
        if 6*P<=4*n*n:
            for t in droporder:
                stay=bits[full^t]
                PH=2*int(ww@(avail*stay[I]*stay[J]))
                if 9*P-3*PH<=4*n*n and color_test(G,t):
                    ctr["induced deletion boxes"]+=1
                    break
            else:
                t=None
            if t is not None:
                continue
        live=Q[np.all(avail[Q],axis=1)]
        for f in (.7,1.,.25):
            if gram_bound(yes,unk,live,f)<=threshold:
                ctr["negative Gram boxes"]+=1
                break
        else:
            ids=np.flatnonzero(unk)
            if not len(ids):
                exact_leaf(yes)
                continue
            score=ww.astype(float)
            if len(live):
                sz=unk[live].sum(axis=1)
                assert np.all(sz>=2)
                score*=1+.08*np.bincount(live.ravel(),weights=np.repeat(1/sz**2,6),
                                          minlength=m)
            j=ids[np.argmax(score[ids])]
            other=s.copy()
            other[j]=0
            s[j]=1
            stack.extend((other,s))
    return not stack,dict(ctr),len(stack)

cases={}
for label,(A,w,g) in [("free",free),("capped",cap)]:
    pin=minimal_pin(A)
    print(label,"groups",g,"w",w.tolist(),"compressed edges",edgelist(A),
          "critical pin",edgelist(pin),flush=True)
    cases[label]=A,w,pin

for label,regime,weights,seconds in [
    ("capped","pinned","original",15),("free","pinned","original",22),
    ("capped","unrestricted","original",40),("free","unrestricted","original",48),
    ("capped","unrestricted","uniform",22),("capped","unrestricted","intermediate",22),
    ("free","pinned","uniform",15),("free","pinned","intermediate",18),
    ("free","unrestricted","intermediate",22)]:
    if time.monotonic()>=deadline:
        break
    A,w,pin=cases[label]
    z=w if weights=="original" else np.ones_like(w) if weights=="uniform" else 1+w//8
    fixed=pin if regime=="pinned" else np.zeros_like(A)
    res=sweep(z,fixed,seconds)
    print(label,regime,weights,"w",z.tolist(),"free binary edges",
          len(z)*(len(z)-1)//2-len(edgelist(fixed)),
          "exhausted,counts,unexplored boxes",res,flush=True)
```
