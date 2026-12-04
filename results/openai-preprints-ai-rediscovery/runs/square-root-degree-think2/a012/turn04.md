```python
# Search directly for the signed-cylinder certificate via its Boolean function.
# h lives on m peripheral bits. Its odd lift has singleton sum E[h(1+sum x)].
import time
from itertools import combinations
from math import isqrt
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

start = time.monotonic()
rng = np.random.default_rng(41397)

def swaps(n):
    out = []
    for i in range(n-1):
        p = list(range(n))
        p[i], p[i+1] = p[i+1], p[i]
        out.append(p)
    return out

def linear15(cuts):
    # Stabilizer of the indicated coordinate subspace flag in GL(4,2).
    return [[(x ^ (((x >> i) & 1) << j))-1 for x in range(1,16)]
            for i in range(4) for j in range(4) if i != j
            and all(not (i < r <= j) for r in cuts)]

def affine16(cuts):
    return [[0]+[v+1 for v in p] for p in linear15(cuts)] + [
        [x ^ (1 << i) for x in range(16)] for i in range(4)]

def grid(a,b,transpose=False):
    G = [[p[i]*b+j for i in range(a) for j in range(b)] for p in swaps(a)]
    G += [[i*b+p[j] for i in range(a) for j in range(b)] for p in swaps(b)]
    if transpose:
        G.append([j*b+i for i in range(a) for j in range(b)])
    return G

def graph6(alternating):
    E = list(combinations(range(6),2))
    perms = swaps(6)
    if alternating:
        perms = [[p[perms[0][i]] for i in range(6)] for p in perms[1:]]
    return [[E.index(tuple(sorted((p[i],p[j])))) for i,j in E] for p in perms]

def extra(G,t):
    n = len(G[0])
    return [p+list(range(n,n+t)) for p in G] + [
        list(range(n))+[n+j for j in p] for p in swaps(t)]

def orbit_matrix(G):
    m = len(G[0])
    N = 1 << m
    X = np.arange(N,dtype=np.int32)
    rep = X.copy()
    for p in G:
        a = np.zeros(N,dtype=np.int32)
        for i,j in enumerate(p):
            a[1<<i:2<<i] = a[:1<<i] | (1<<j)
        # Close the orbits under the subgroup already processed AND this generator.
        old = rep
        par = np.arange(N,dtype=np.int32)
        u,v = old,old[a]
        while True:
            x,y = par[u],par[v]
            neq = x != y
            if not np.any(neq):
                break
            np.minimum.at(par,np.maximum(x[neq],y[neq]),np.minimum(x[neq],y[neq]))
            while True:
                q = par[par]
                if np.array_equal(q,par):
                    break
                par = q
        rep = par[old]
    roots,oid,cnt = np.unique(rep,return_inverse=True,return_counts=True)
    wt = np.fromiter((i.bit_count() for i in range(N)),np.int8,N)
    if len(roots)>740:
        return None
    W = np.empty((len(roots),len(roots)),dtype=np.int64)
    for j,s in enumerate(roots):
        neg = (wt[X & s] & 1).astype(bool)
        W[j] = cnt - 2*np.bincount(oid[neg],minlength=len(roots))
    assert np.array_equal(W @ W, N*np.eye(len(roots),dtype=np.int64))
    return roots,wt[roots].astype(np.int64),cnt,W,oid

def bounded_count(costs,B,limit):
    dp = np.zeros(B+1,dtype=np.int64)
    dp[0] = 1
    for v in costs:
        if v:
            dp[v:] += dp[:-v]
        else:
            dp *= 2
        np.minimum(dp,limit,out=dp)
    return min(limit,int(dp.sum()))

def subsets(cols,cost,key,B,keep):
    C = np.zeros(1,dtype=np.int64)
    H = np.zeros(1,dtype=np.int64)
    M = np.zeros(1,dtype=np.uint64)
    for j,i in enumerate(cols):
        ok = C <= B-cost[i]
        C,H,M = (np.concatenate((C,C[ok]+cost[i])),
                 np.concatenate((H,(H[ok]+key[i])&keep)),
                 np.concatenate((M,M[ok] | np.uint64(1<<j))))
    return C,H,M

def exact_half(m,d,w,c,W,deadline):
    # A sign polynomial of degree <= d is determined by either parity half
    # when 2d<m: truncate twice its extension by zero to levels <=d.
    N,den = 1<<m,1<<(m-1)
    low = np.where(w<=d)[0]
    best = None
    limit = 450001
    for parity in [1,0]:
        J = np.where(w%2==parity)[0]
        t = 1+m-2*w[J]
        base = np.where(t<0,-1,1)
        cost = c[J]*abs(t)
        B = (int(cost.sum())-isqrt(d*den*den)-1)//2
        if B<0:
            return 'exact exclusion (parity score)',None
        avail = sorted(np.where(cost<=B)[0],key=lambda j:cost[j])
        l,r = avail[::2],avail[1::2]
        if max(len(l),len(r))>63:
            continue
        nl,nr = (bounded_count(cost[a],B,limit) for a in [l,r])
        if max(nl,nr)>=limit:
            continue
        if best is None or nl+nr<best[0]:
            best = nl+nr,J,base,cost,B,l,r
    if best is None:
        return 'large',None
    _,J,base,cost,B,l,r = best
    D = W[:,low] @ W[np.ix_(low,J)]
    V = D*base
    residual = V.sum(axis=1)-den
    if np.any(residual%2):
        return 'exact exclusion (parity congruence)',None
    target = residual//2
    # Hashes only discard provably incompatible pairs; check matches exactly.
    mix = rng.integers(0,den,size=(3,len(w)),dtype=np.int64)
    out = (mix @ V)%den
    dest = (mix @ target)%den
    key = out[0]+(out[1]<<m)+(out[2]<<(2*m))
    goal = int(dest[0]+(dest[1]<<m)+(dest[2]<<(2*m)))
    keep = (den-1)*(1+(1<<m)+(1<<(2*m)))
    guard = den*(1+(1<<m)+(1<<(2*m)))
    lc,lh,lm = subsets(l,cost,key,B,keep)
    rc,rh,rm = subsets(r,cost,key,B,keep)
    order = np.argsort(rh)
    rh,rc,rm = rh[order],rc[order],rm[order]
    need = (goal+guard-lh)&keep
    lo = np.searchsorted(rh,need)
    hi = np.searchsorted(rh,need,side='right')
    def support(cols,mask):
        mask = int(mask)
        while mask:
            z = mask & -mask
            yield cols[z.bit_length()-1]
            mask ^= z
    tested = 0
    for i in np.flatnonzero(lo<hi):
        if time.monotonic()>deadline or tested>350000:
            return 'partial',None
        subset_l = list(support(l,lm[i]))
        for j in range(lo[i],hi[i]):
            if lc[i]+rc[j]>B:
                continue
            tested += 1
            q = base.copy()
            q[subset_l+list(support(r,rm[j]))] *= -1
            u = D @ q
            if np.all(abs(u)==den) and np.array_equal(u[J],den*q):
                return 'witness',u//den
    return f'exact exclusion ({len(lc)}+{len(rc)} half-list entries)',None

def mip_search(m,d,w,c,W,seconds):
    # Integer Fourier granularity: for the degree-d indicator b=(1-h)/2,
    # 2^d * E[b chi_S] is integral by its integer multilinear expansion.
    high = W[w>d]
    I = np.where(w<=1)[0]
    a,b = len(w),len(I)
    A = np.block([[high,np.zeros((len(high),b))],
                  [W[I],-(1<<(m-d))*np.eye(b)]])
    unit = 1<<(d-1)
    upper = unit-1-isqrt(d*unit*unit)
    row = np.r_[np.zeros(a),c[I]]
    # Reflect each singleton orbit to align it, then use -h(-x)
    # if needed to ensure nonnegative mean without changing singletons.
    lower_bounds = np.r_[np.zeros(a),np.where(w[I]==0,0,-unit)]
    upper_bounds = np.r_[np.ones(a),np.where(w[I]==0,unit,0)]
    res = milp(np.zeros(a+b),integrality=np.ones(a+b),
               bounds=Bounds(lower_bounds,upper_bounds),
               constraints=[LinearConstraint(A,0,0),LinearConstraint(row,-np.inf,upper)],
               options={'time_limit':seconds,'mip_rel_gap':0.0})
    if res.x is not None:
        return 'MIP candidate',1-2*np.rint(res.x[:a]).astype(np.int64)
    return ('solver infeasible' if res.status==2 else 'solver timeout'),None

models = []
for cuts in [(),(1,),(2,),(3,),(1,3),(1,2),(2,3)]:
    models.append(('GL15'+str(cuts),linear15(cuts)))
for t in [False,True]:
    models.append(('K6-alt'+str(t),graph6(t)))
models += [('grid3x5',grid(3,5)),('grid2x8',grid(2,8)),
           ('grid4x4T',grid(4,4,True)),('grid4x4',grid(4,4)),
           ('grid3x6',grid(3,6)),('grid2x9',grid(2,9))]
for cuts in [(),(1,),(2,),(3,),(1,3)]:
    models.append(('AGL16'+str(cuts),affine16(cuts)))

def run():
    totals = {}
    seen = set()
    for pad in [0,1,2,3,4]:
        for name,G in models:
            if time.monotonic()-start>267:
                print('Time budget; counts:',totals)
                return
            m = len(G[0])+pad
            if m>19:
                continue
            label = name+'+'+str(pad)
            data = orbit_matrix(extra(G,pad))
            if data is None:
                continue
            roots,w,c,W,oid = data
            for d in [7,9]:
                if m<2*d+1:
                    continue
                sig = (d,m,tuple(zip(w.tolist(),c.tolist())),W.tobytes())
                if sig in seen:
                    continue
                seen.add(sig)
                status,h = exact_half(m,d,w,c,W,time.monotonic()+3.5)
                if h is None and status in ['large','partial']:
                    status,h = mip_search(m,d,w,c,W,2.7)
                totals[status.split(' (')[0]] = totals.get(status.split(' (')[0],0)+1
                print(label,'d',d,'orbits',len(w),status,flush=True)
                if h is None:
                    continue
                # Independently validate the full truth table, not just orbit rows.
                vals = h[oid]
                sp = vals.copy()
                for j in range(m):
                    v = sp.reshape(-1,2,1<<j)
                    x,y = v[:,0].copy(),v[:,1].copy()
                    v[:,0],v[:,1] = x+y,x-y
                coeff = int(sp[0]+sum(sp[1<<j] for j in range(m)))
                actual = max((i.bit_count() for i in np.flatnonzero(sp).tolist()),default=0)
                if not(np.all(abs(vals)==1) and actual<=d and coeff>0
                       and coeff**2>d*(1<<(2*m))):
                    print('discarded in exact validation')
                    continue
                code = sum(1<<j for j in np.flatnonzero(h<0).tolist())
                print('VERIFIED FINITE SEED',label,'m',m,'degree cap',actual,
                      'singleton numerator',coeff,'denominator',1<<m,
                      'negative orbit bitset',hex(code),'orbit reps',roots.tolist())
                return
    print('Counts:',totals)

run()
```
