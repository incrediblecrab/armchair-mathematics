```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from pathlib import Path
import tempfile, time, gzip, json, hashlib
import numpy as np
from scipy.optimize import linprog

tic = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="trade-layer-cert17-", dir="."))
print("certificate directory:", out.resolve(), flush=True)

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@cache
def L(n,r):
    return sum(C(n,i) for i in range(r+1))

@cache
def K(n,t):
    if t == 0:
        return 1 << n
    r,e = divmod(n-t,2)
    return (1 << e)*L(n-e,r)

# Each entry below was exhaustively computed in turn 1; retain its
# short independent replay here rather than assuming old slack results.
def inner(d):
    params = [(p,17-d-p) for p in range(2,(17-d)//2+1,2)]
    vertices = []
    for s in range(1<<d):
        f = [(s & ((1<<j)-1)).bit_count() for j in range(d+1)]
        peak = max(2*z-j for j,z in enumerate(f))
        for a in range(peak//2+1):
            for b in range((peak+d-2*f[-1])//2+1):
                vertices.append((a,f,b))
    N = len(vertices)
    nb = [0]*N
    for i,(a,f,b) in enumerate(vertices):
        for j in range(i):
            A,g,B = vertices[j]
            rhs = max(a+A,f[-1]+g[-1]+b+B-d)
            if any(x+y-jj >= rhs for jj,(x,y) in enumerate(zip(f,g))):
                nb[i] |= 1<<j
                nb[j] |= 1<<i
    W = [[C(p,a)*C(q,b) for a,f,b in vertices] for p,q in params]
    best = [0]*len(W)
    count = 0
    def dfs(P,X,w):
        nonlocal count
        if not P:
            if not X:
                count += 1
                for j,u in enumerate(w):
                    best[j] = max(best[j],u)
            return
        pool = P|X
        first = []
        while pool and len(first)<8:
            v = pool&-pool
            pool ^= v
            first.append(v.bit_length()-1)
        u = max(first,key=lambda i:(P&nb[i]).bit_count())
        avail = P & ~nb[u]
        while avail:
            v = avail&-avail
            avail ^= v
            i = v.bit_length()-1
            dfs(P&nb[i],X&nb[i],[s+ws[i] for s,ws in zip(w,W)])
            P ^= v
            X |= v
    dfs((1<<N)-1,0,[0]*len(W))
    print("inner replay",d,N,count,best,flush=True)
    return dict(zip(params,best))

exact = {}
for d in (1,3,5,7):
    exact.update(inner(d))

# A strict trade has either one top type or none. With one top the
# one-top Kneser product bound from turn 3 applies independently of
# the seed sieve. The following now checks the entire finite triangle.
layers = [(a,b) for a in range(8) for b in range(8-a)]
H = []
for a,b in layers:
    t,u = sorted((2*a,2*b))
    if not t:
        cap = K(17,u)
    elif (t,u) in exact:
        cap = exact[t,u]
    else:
        cap = min(2*L(16,8-a-b),K(17,t)*K(17,u)//(1<<17))
    H.append(cap)
coeff = [sum(v*factorial(8-a)//factorial(b) for (a,b),v in zip(layers,H)
             if a+b==8-j) for j in range(1,9)]
def ratio(x):
    return sum(Fraction(c,x**j) for j,c in enumerate(coeff,1))
Q = next(q for q in range(8,1500) if ratio(q-7)<1)
print("large-q certificate",Q,coeff,str(ratio(Q-7)),flush=True)

# Anticode cardinality on a product of two uniform slices. In a layer
# (a,b), at trace rank k, the sum of the two Johnson distances is at most
# D=min(k-2a,17-k-2b). Resolve each prefix/suffix cell as an upper bound;
# this does not impose invariance of the family in either block.
@cache
def eigen(m,k):
    # e[s,i] = eigenvalue of distance-i adjacency on the s-th Johnson
    # eigenspace. Obtain it by inclusion-exclusion on s distinguished
    # pairs of coordinates. The trivial row gives the valencies.
    vals = [[sum((-1)**(s-j)*C(s,j)*C(k-j,k-i-j)*
                 C(m-k-s+j,i-s+j) for j in range(s+1))
             for i in range(k+1)] for s in range(k+1)]
    assert vals[0]==[C(k,i)*C(m-k,i) for i in range(k+1)]
    assert all(row[0]==1 for row in vals)
    return vals

dcerts = {}
def cellcap(m,k,v,h,D):
    k,h = min(k,m-k),min(h,v-h)
    if (m,k)>(v,h):
        m,k,v,h = v,h,m,k
    return dcap(m,k,v,h,D)

@cache
def dcap(m,k,v,h,D):
    if D<0:
        return 0
    if D>=k+h:
        return C(m,k)*C(v,h)
    if not D:
        return 1
    E,G = eigen(m,k),eigen(v,h)
    pairs = [(i,j) for i in range(k+1) for j in range(h+1) if 1<=i+j<=D]
    eigs = [(s,t) for s in range(k+1) for t in range(h+1) if s or t]
    Z = np.array([[E[s][i]*G[t][j] for i,j in pairs] for s,t in eigs],np.int64)
    val = [E[0][i]*G[0][j] for i,j in pairs]
    # Distance distribution A00=1, 0<=Aij<=val_ij. Positive
    # semidefiniteness gives 1+sum Aij*Z[row,ij]/val_ij >= 0.
    res = linprog(-np.ones(len(val)),A_ub=-Z/np.array(val),b_ub=np.ones(len(Z)),
                  bounds=[(0,v0) for v0 in val],method="highs")
    assert res.success,res.message
    scale = 1<<28
    ys = [max(0,round(float(z)*scale)) for z in -res.ineqlin.marginals]
    def audit(ys):
        rem = [scale*w+sum(y*int(Z[i,j]) for i,y in enumerate(ys) if y)
               for j,w in enumerate(val)]
        return (scale+sum(ys)+sum(max(0,x) for x in rem))//scale
    ub = audit(ys)
    dcerts[(m,k,v,h,D)] = (ub,[(i,y) for i,y in enumerate(ys) if y])
    return ub

@cache
def uniform(n,k,t):
    if t<=max(0,2*k-n):
        return C(n,k)
    if t>k:
        return 0
    return max(sum(C(t+2*r,j)*C(n-t-2*r,k-j) for j in range(t+r,k+1))
               for r in range((n-t)//2+1))

S = np.arange(1<<17,dtype=np.int32)
pc = np.fromiter((i.bit_count() for i in range(1<<17)),np.int16)
F = np.array([pc[S&((1<<j)-1)] for j in range(18)])
peak = (2*F-np.arange(18,dtype=np.int16)[:,None]).max(axis=0)
hist = {}
uc = {}
for i,(a,b) in enumerate(layers):
    good = peak>=np.maximum(2*a,2*pc+2*b-17)
    for k in range(18):
        uc[i,k] = uniform(17,k,max(2*a,2*k-17+2*b))
    for j in range(18):
        counts = np.bincount((pc[good]*18+F[j,good]).astype(int),
                             minlength=324).reshape(18,18)
        for k in range(18):
            for y in np.flatnonzero(counts[k]):
                y = int(y)
                counts[k,y] = min(int(counts[k,y]),cellcap(j,y,17-j,k-y,
                                                          min(k-2*a,17-k-2*b)))
        # Number in rank k with at least y prefix hits.
        hist[i,j] = counts[:,::-1].cumsum(axis=1)[:,::-1]
print("audited two-slice distance LPs:",len(dcerts),"setup seconds",
      round(time.monotonic()-tic,2),flush=True)

# Classify a zero-top clique by its first occupied (a,b,rank) in this
# order. If a member of that rank exists, its left-shifted prefix trace
# [rank] exists as well. ALL remaining types must pass against that seed;
# earlier rank cells really are empty, not merely discounted. Everything
# below is an upper bound on arbitrary simultaneously chosen outsiders.
order = sorted([(a,b,k) for a,b in layers for k in range(2*a,18-2*b)],
               key=lambda z:(-z[0]-z[1],abs(z[2]-8.5),abs(z[0]-z[1]),z))
pos = {x:i for i,x in enumerate(order)}
caps = []
for index,(A,B,j) in enumerate(order):
    vec = []
    for i,(a,b) in enumerate(layers):
        nb = 0
        for k in range(2*a,18-2*b):
            if pos[a,b,k]<index:
                continue
            y = max(a+A,k+b+B-17+j)
            if y<=min(j,k):
                nb += min(uc[i,k],int(hist[i,j][k,y]))
        vec.append(min(nb,H[i]))
    caps.append(vec)

@cache
def onetop(p,q,r):
    t = 8-r
    m,v = p+2*r,q+2*t+1
    cy,sy = C(v,t+1),C(v-1,t)
    return L(m,r)*L(v,t)+sum(max(C(m,h)*sy,C(m-1,h-1)*cy)
                              for h in range(r+1))

bs = [[L(p+2*r,r) for r in range(9)] for p in range(Q)]
bc = [[C(p,r) for r in range(9)] for p in range(Q)]
# Precontract layer polynomials in q. All arithmetic, including large
# binomial products above the int64 range, is Python integer arithmetic.
def contract(vec,cq):
    z = [0]*8
    for (a,b),w in zip(layers,vec):
        z[a] += w*cq[b]
    return z

cnt = dict(total=0,coarse=0,zero_coarse=0,one_checked=0,one_failed=0,
           seed_tested=0,seed_failed=0,zero_seed_closed=0)
unresolved = []
priority = []
nearest = []
for q in range(2,Q):
    cq = bc[q]
    lower = contract(H,cq)
    poly = None
    for p in range(2,q+1):
        cnt["total"] += 1
        cp = bc[p]
        vals = [2*x*y for x,y in zip(bs[p],reversed(bs[q]))]
        best = max(vals)
        low = sum(x*y for x,y in zip(cp,lower))
        top = max(x*y for x,y in zip(cp,reversed(cq)))
        if low+top<=best:
            cnt["coarse"] += 1
            continue
        lone = []
        for r in range(max(0,8-q),min(8,p)+1):
            for e,z in enumerate((onetop(p,q,r),onetop(q,p,8-r))):
                cnt["one_checked"] += 1
                if z>best:
                    cnt["one_failed"] += 1
                    lone.append([r,e,z-best])
        seeds = []
        if low<=best:
            cnt["zero_coarse"] += 1
        else:
            if poly is None:
                poly = [contract(x,cq) for x in caps]
            for i,((a,b,k),row) in enumerate(zip(order,poly)):
                if a>p or b>q:
                    continue
                z = sum(x*y for x,y in zip(cp,row))
                cnt["seed_tested"] += 1
                if z>best:
                    cnt["seed_failed"] += 1
                    seeds.append(i)
                if (p,q)==(4,4):
                    priority.append((a,b,k,z-best))
            if not seeds:
                cnt["zero_seed_closed"] += 1
        if seeds or lone:
            unresolved.append([p,q,seeds,lone])
            if q<=25:
                r,t = sorted(range(9),key=lambda h:-vals[h])[:2]
                nearest.append((Fraction(best-vals[t],best),p,q,r,t,len(seeds)))
print("complete finite sieve",cnt,"residual parameter pairs",len(unresolved),
      "largest remaining q",max((z[1] for z in unresolved),default=None),flush=True)
print("priority seed results by highest a+b (total, open, largest gain bound):",
      [(ell,len(v),sum(x>0 for x in v),max(v)) for ell in range(8)
       if (v:=[z for a,b,k,z in priority if a+b==ell])],flush=True)
print("nearest remaining cases (split gap/B,p,q,r,t,open zero-top seeds):",
      [(str(g),p,q,r,t,l) for g,p,q,r,t,l in sorted(nearest)[:12]],flush=True)
payload = dict(Q=Q,coeff=coeff,layers=layers,H=H,order=order,caps=caps,
               normalized_dual_scale=1<<28,
               slice_duals=[[list(key),v,du] for key,(v,du) in sorted(dcerts.items())],
               residual=unresolved,statistics=cnt,priority=priority)
raw = json.dumps(payload,separators=(",",":")).encode()
(out/"layer-sieve.json.gz").write_bytes(gzip.compress(raw,mtime=0))
print("sieve certificate uncompressed SHA256",hashlib.sha256(raw).hexdigest(),
      "elapsed seconds",round(time.monotonic()-tic,2),flush=True)
```
