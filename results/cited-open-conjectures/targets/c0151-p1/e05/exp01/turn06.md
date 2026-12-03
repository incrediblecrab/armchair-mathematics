```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import time
from itertools import combinations
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np

start = time.monotonic()
end = start + 238

def hasedge(s, F):
    while s:
        b = s & -s
        s ^= b
        if F[b.bit_length()-1] & s:
            return True
    return False

def generate(parents, n):
    k = n-1
    buckets, out = {}, []
    edges = list(combinations(range(n), 2))
    for F in parents:
        for S in range(1 << k):
            if time.monotonic() > start+94:
                return None
            deg = S.bit_count()
            if deg > 2*n//3 or any(F[i].bit_count()+((S>>i)&1)<deg for i in range(k)):
                continue
            if any(not hasedge(S & F[i],F) for i in range(k) if not (S>>i)&1):
                continue
            inside = [i for i in range(k) if (S>>i)&1]
            pairs = [(i,j) for i,j in combinations(inside,2) if (F[i]>>j)&1]
            ids = {e:1<<i for i,e in enumerate(pairs)}
            tris = [ids[i,j]|ids[i,l]|ids[j,l] for i,j,l in combinations(inside,3)
                    if (i,j) in ids and (i,l) in ids and (j,l) in ids]
            stack, seen = [0], set()
            while stack:
                cut = stack.pop()
                if cut in seen:
                    continue
                seen.add(cut)
                tri = next((t for t in tris if not t&cut),0)
                if tri:
                    while tri:
                        b = tri & -tri
                        tri ^= b
                        stack.append(cut|b)
                    continue
                if len({t&cut for t in tris if (t&cut).bit_count()==1}) != cut.bit_count():
                    continue
                R = [r|(((S>>i)&1)<<k) for i,r in enumerate(F)]+[S]
                for t,(i,j) in enumerate(pairs):
                    if (cut>>t)&1:
                        R[i]^=1<<j
                        R[j]^=1<<i
                ds = [r.bit_count() for r in R]
                if min(ds)<deg or any(not hasedge(R[i]&R[j],R)
                                      for i,j in edges if not (R[i]>>j)&1):
                    continue
                sig = tuple(sorted((ds[i],tuple(sorted(ds[j] for j in range(n)
                                                        if (R[i]>>j)&1)))
                                   for i in range(n)))
                G = nx.Graph()
                G.add_nodes_from(range(n))
                G.add_edges_from((i,j) for i,j in edges if (R[i]>>j)&1)
                bucket = buckets.setdefault(sig,[])
                if not any(nx.is_isomorphic(G,H) for H in bucket):
                    bucket.append(G)
                    out.append(tuple(R))
    return out

@lru_cache(None)
def geometry(k):
    t = np.arange(1<<k)
    return t, (t[:,None]>>np.arange(k))&1

@lru_cache(None)
def setup(F):
    k = len(F)
    t,bits = geometry(k)
    full = (1<<k)-1
    ind = [s for s in range(full+1) if not hasedge(s,F)]
    two = {a|b for i,a in enumerate(ind) for b in ind[i:]}
    three = {a|b for a in two for b in ind}
    if full in three:
        return None
    hs = [s for s in three if all(s|(1<<i) not in three
                                 for i in range(k) if not (s>>i)&1)]
    A = np.array([[(r>>j)&1 for j in range(k)] for r in F],dtype=np.int64)
    Ms = [4-9*A+3*A*bits[s,:,None]*bits[s] for s in hs]
    faces = []
    for h in (1,2,3):
        for S in combinations(range(k),h):
            if all(A[e] for e in combinations(S,2)):
                mask = sum(1<<i for i in S)
                anchors = t[(t&mask)==0]
                offsets = np.array([sum(1<<i for i in U) for v in range(h+1)
                                    for U in combinations(S,v)])
                faces.append((list(S),anchors,anchors[:,None]+offsets))
    return A,Ms,faces

def compress(R):
    groups = {}
    for i,r in enumerate(R):
        groups.setdefault(r,[]).append(i)
    g = list(groups.values())
    F = tuple(sum(1<<j for j,T in enumerate(g) if (R[S[0]]>>T[0])&1) for S in g)
    return F,np.array([len(S) for S in g],dtype=np.int64)

def gram(A,w):
    d = np.sqrt(w)
    lam,U = np.linalg.eigh(d[:,None]*A*d)
    neg = lam<0
    q = 32
    T = np.rint(q*U[:,neg]*np.sqrt(-lam[neg])/d[:,None]).astype(np.int64)
    K = T@T.T
    return 4*q**4 - 9*(K*K+A*np.maximum(0,q**4+2*q*q*K))

def adjugate(M,S):
    a = int(M[S[0],S[0]])
    if a<=0:
        return None
    if len(S)==1:
        return a,((1,),)
    b,d = int(M[S[0],S[1]]),int(M[S[1],S[1]])
    h = a*d-b*b
    if h<=0:
        return None
    if len(S)==2:
        return h,((d,-b),(-b,a))
    c,e,f = int(M[S[0],S[2]]),int(M[S[1],S[2]]),int(M[S[2],S[2]])
    adj = ((d*f-e*e,c*e-b*f,b*e-c*d),
           (c*e-b*f,a*f-c*c,b*c-a*e),
           (b*e-c*d,b*c-a*e,h))
    det = a*adj[0][0]+b*adj[0][1]+c*adj[0][2]
    return (det,adj) if det>0 else None

def exact_box(M,A,faces,corners,width):
    # A minimizing point with the fewest open coordinates has positive
    # definite Hessian on those coordinates. For every nonedge ij,
    # Mii+Mjj-2Mij <= 0, so its open coordinates must form a clique.
    # This applies both to deletion matrices and to the PSD residual bound.
    diag = M.diagonal()
    assert np.all((diag[:,None]+diag-2*M)[A==0]<=0)
    k = len(A)
    assert 8*k*k*int(np.max(np.abs(M)))*int(corners.max())**2 < 2**62
    grad = corners@M
    p = np.einsum("ij,ij->i",corners,grad)
    im = int(np.argmin(p))
    if p[im]<0:
        return False,corners[im]
    v4 = 4*int(p[im])
    losses = np.maximum(0,diag)*width**2
    if v4>=sum(sorted(map(int,losses),reverse=True)[:3]):
        return True,None
    for S,anchors,indices in faces:
        loss = int(losses[S].sum())
        if v4>=loss:
            continue
        bad = anchors[4*p[indices].min(axis=1)<loss]
        if not len(bad):
            continue
        data = adjugate(M,S)
        if data is None:
            continue
        det,adj = data
        widths = [int(width[i]) for i in S]
        for j in bad:
            g = [int(grad[j,i]) for i in S]
            y = [-sum(a*b for a,b in zip(row,g)) for row in adj]
            if not all(0<u<det*v for u,v in zip(y,widths)):
                continue
            if det*int(p[j])+sum(z*u for z,u in zip(g,y))<0:
                # The rejection was exact; only the next proposed kernel
                # uses this floating copy of the exact rational minimizer.
                x = corners[j].astype(float)
                x[S] += [u/det for u in y]
                return False,x
    return True,None

def cover(F,mass,b,cap):
    A,Ms,faces = setup(F)
    k = len(F)
    bits = geometry(k)[1]
    stack = [(16*mass,16*b*mass,None)]
    ct = Counter()
    while stack and ct["nodes"]<cap and time.monotonic()<end:
        low,high,old = stack.pop()
        ct["nodes"]+=1
        width = high-low
        mid = low+high
        corners = low+bits*width
        for M in sorted(Ms,key=lambda M:-int(mid@M@mid)):
            if exact_box(M,A,faces,corners,width)[0]:
                ct["deletion boxes"]+=1
                break
        else:
            samples = [mid,low,high]
            if old is not None:
                samples.insert(0,old)
            failed = []
            for t in range(8):
                x = samples[t] if t<len(samples) else failed[-1]
                M = gram(A,x)
                ok,z = exact_box(M,A,faces,corners,width)
                if ok:
                    ct["PSD boxes"]+=1
                    break
                failed.append(z)
            else:
                sizes = width/mass
                if max(width)<2:
                    return False,ct
                # Scheduling only: prefer coordinates separating failures.
                spread = np.ptp(np.array(failed,dtype=float),axis=0)/mass
                j = int(np.argmax(np.where(width>=2,sizes+.55*spread,-1)))
                h,l = high.copy(),low.copy()
                h[j]=l[j]=(low[j]+high[j])//2
                stack.extend(((low,h,failed[-1]),(l,high,failed[-1])))
    return not stack,ct

families = {}
parents = [(0,)]
for n in range(2,12):
    parents = generate(parents,n)
    if parents is None:
        break
    if n>=6:
        families[n]=parents
    print("order/maximal templates",n,len(parents),flush=True)

for b,cap in [(4,180),(8,150),(16,100)]:
    for n,graphs in families.items():
        if time.monotonic()>=end:
            break
        ct=Counter()
        first=None
        for R in graphs:
            if time.monotonic()>=end:
                break
            F,mass=compress(R)
            if setup(F) is None:
                ct["3-colorable templates"]+=1
                continue
            ok,stats=cover(F,mass,b,cap)
            ct.update(stats)
            ct["covered non-3-colorable" if ok else "unresolved"]+=1
            if not ok and first is None:
                first=(F,mass.tolist())
        print("order,ratio",n,b,"counts",dict(ct),"first unresolved compressed",first,
              "templates not reached",len(graphs)-ct["3-colorable templates"]
              -ct["covered non-3-colorable"]-ct["unresolved"],flush=True)
```
