```python
from math import gcd
from functools import lru_cache
import numpy as np
from time import monotonic

# Test a stronger obstruction: relative to a fixed first atom, must every
# compatible mate put its long progression entirely on the first long row?
# If so, three disjoint long progressions need 3(b+1)>n sites on that row.
def run(b):
    n = 3*b+1
    q = n*n
    X = np.arange(q, dtype=np.int32)//n
    Y = np.arange(q, dtype=np.int32)%n
    neg = ((-X)%n)*n + (-Y)%n
    units = [r for r in range(n) if gcd(r,n)==1]
    steps = [d for d in range(n) if n//gcd(d,n) >= b]
    def offset(d,e):
        return 3*(d*(b+1)*b//2 + e*b*(b-1)//2)
    def base(d,e):
        a = offset(d,e)
        return tuple(sorted([(j*d%n)*n+1 for j in range(b+1)]
                           +[((a+j*e)%n)*n+2 for j in range(b)]))
    bases = {base(d,e):(d,e) for d in steps[::-1] if n//gcd(d,n)>=b+1
                            for e in steps[::-1]}
    left = set(bases)
    reps = []
    while left:
        key = min(left,key=bases.get)
        d,e = bases[key]
        reps.append((d,e))
        # Only quotient by matrices (r,s;0,1), which preserve the designated
        # long row. Any additional orbit duplication is harmless.
        for r in units:
            for j in range(b+1):
                s = -r*j*d
                left.discard(tuple(sorted(((r*(z//n)+s*(z%n))%n)*n+z%n for z in key)))

    def flags(d,e):
        f = np.zeros(q,dtype=np.uint32)
        a = offset(d,e)
        def ts(L,k,v):
            lo = k*(k-1)//2
            return np.unique((np.arange(lo,lo+k*(L-k)+1)*v)%n)
        D = [ts(b+1,k,d) for k in range(b+1)]
        E = [ts(b,k,e) for k in range(b+1)]
        for k in range(1,b+1):
            for j in range(k+1):
                i = k-j
                xx = np.unique((D[i][:,None]+E[j]+a*j)%n)
                f[n*xx+i+2*j] |= 1<<k
        assert set(np.flatnonzero(f&2)) == set(base(d,e))
        return f
    fs = [flags(*de) for de in reps]
    common = np.bitwise_and.reduce(fs)
    # First classify maps by exact second row and first row modulo 2.
    classes = [(u,v,r,s) for u in range(n) for v in range(n) if gcd(u,v,n)==1
               for r in range(2) for s in range(2) if (r*v-s*u)%2==1]
    U,V,R,S = np.array(classes,dtype=np.int32).T
    pc = np.empty((q,len(classes)),dtype=np.uint16)
    for z in range(q):
        pc[z] = ((R*X[z]+S*Y[z])%2)*n + (U*X[z]+V*Y[z])%n
    glsize = sum(gcd(u,v,n)==1 for u in range(n) for v in range(n))*n*len(units)
    @lru_cache(None)
    def lifts(cid):
        u,v,a,c = classes[cid]
        return [(r,s,u,v) for r in range(a,n,2) for s in range(c,n,2)
                if gcd(r*v-s*u,n)==1]
    @lru_cache(None)
    def sorted_support(j):
        f = common if j<0 else fs[j]
        return sorted(map(int,np.flatnonzero(f)),
                      key=lambda z:(bool(int(f[z])&2),int(f[z]).bit_count()),reverse=True)
    def coarse(j,ids,cb):
        f = common if j<0 else fs[j]
        zs = sorted_support(j)
        for start in range(0,len(zs),12):
            if not len(ids): break
            Z = np.array(zs[start:start+12])
            ids = ids[~np.any(cb[pc[np.ix_(Z,ids)]] & f[Z,None],axis=0)]
        return ids

    surviving_classes = surviving_maps = 0
    nonaligned_mates = set()
    specimens = []
    for ia,fa in enumerate(fs):
        ban = (fa&2).copy()
        for k in range(1,b+1):
            m = sum(1<<l for l in (b-k,b+1-k) if 1<=l<=b)
            ban[neg[np.flatnonzero(fa & (1<<k))]] |= m
        # A bit surviving this AND forbids that length for every lift of
        # the horizontal parity, hence excludes the whole matrix class.
        cb = np.bitwise_and.reduce(ban.reshape(n//2,2,n),axis=0).ravel()
        ids = coarse(-1,np.arange(len(classes)),cb)
        for ib,(d,e) in enumerate(reps):
            eligible = ids[(V[ids]!=1)|((U[ids]*d)%n!=0)]
            if not len(eligible): continue
            cids = coarse(ib,eligible,cb)
            if not len(cids): continue
            surviving_classes += len(cids)
            mats = np.array([m for c in cids for m in lifts(int(c))],dtype=np.int32)
            surviving_maps += len(mats)
            f = fs[ib]
            zs = sorted_support(ib)
            for start in range(0,len(zs),12):
                if not len(mats): break
                Z = np.array(zs[start:start+12])
                r,s,u,v = mats.T
                x,y = X[Z,None],Y[Z,None]
                image = ((r*x+s*y)%n)*n + (u*x+v*y)%n
                mats = mats[~np.any(ban[image] & f[Z,None],axis=0)]
            Z = np.flatnonzero(f&2)
            for row in mats:
                r,s,u,v = map(int,row)
                image = tuple(sorted(map(int,((r*X[Z]+s*Y[Z])%n)*n+(u*X[Z]+v*Y[Z])%n)))
                nonaligned_mates.add((ia,image))
                if len(specimens)<2:
                    specimens.append((reps[ia],(d,e),(r,s,u,v)))
    print("b,n,base reps,|GL|,nonaligned classes after parity sieve,exact lifts tested,"
          "distinct nonaligned compatible mates:",b,n,len(reps),glsize,surviving_classes,
          surviving_maps,len(nonaligned_mates),"examples:",specimens,flush=True)

start = monotonic()
for b in (3,5,7,9,11,13,15,17,19):
    if monotonic()-start > 185: break
    run(b)
    print("elapsed",round(monotonic()-start,1),flush=True)
```
