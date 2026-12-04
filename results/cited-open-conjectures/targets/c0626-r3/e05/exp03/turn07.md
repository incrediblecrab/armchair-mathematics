```python
import itertools as it
import time
from collections import Counter
from functools import lru_cache
import numpy as np

start = time.monotonic()
A = np.zeros((6,24), dtype=np.int16)
for h in range(24):
    j,i = divmod(h,4)
    A[0,h] = 1
    A[1+i//2,h] = 1-2*(i%2)
    A[3+j//2,h] = 1-2*(j%2)

def unpack(c):
    return np.array([(v//3**i)%3 for v in c for i in range(4)], dtype=np.int16)

def sortcols(c):
    return tuple(v for pair in sorted(tuple(sorted(c[i:i+2])) for i in (0,2,4))
                 for v in pair)

def rowmaps(radix):
    return [[sum(((a//radix**i)%radix)*radix**p[i] for i in range(4))
             for a in range(radix**4)] for p in it.permutations(range(4))
            if (p[0]^p[1])==(p[2]^p[3])==1]

@lru_cache(None)
def digits(d):
    return ((np.arange(3**d)[:,None]//(3**np.arange(d)))%3).astype(np.int16)

def reduce(C,mod):
    B = A[:,C].copy()%mod
    piv = []
    for j in range(len(C)):
        k = len(piv)
        nz = np.flatnonzero(B[k:,j]%3)
        if not len(nz):
            continue
        v = k+int(nz[0])
        B[[k,v]] = B[[v,k]]
        B[k] = (pow(int(B[k,j]),-1,mod)*B[k])%mod
        g = B[:,j].copy()
        g[k] = 0
        B = (B - g[:,None]*B[k])%mod
        piv.append(j)
    return B,piv,sorted(set(range(len(C)))-set(piv))

# Rebuild the 103 exceptional core orbits in this process.
def rebuild():
    bm,tm = rowmaps(2),rowmaps(3)
    pairs = [(a,b) for a in range(16) for b in range(a,16)]
    doubles = {m:np.array([v for v in range(1<<m) if v.bit_count()==21-m])
               for m in (11,12)}
    bad = set()
    for ps in it.combinations_with_replacement(pairs,3):
        c = sum(ps,())
        m = sum(q.bit_count() for q in c)
        if m not in doubles or any(sortcols(tuple(f[a] for a in c))<c for f in bm):
            continue
        C = [4*j+i for j,v in enumerate(c) for i in range(4) if (v>>i)&1]
        B,piv,free = reduce(C,3)
        U = digits(len(free))
        Z = np.empty((len(U),m),dtype=np.int16)
        Z[:,free] = U
        Z[:,piv] = (-U @ B[:len(piv),free].T)%3
        Z = Z[Z.sum(axis=1)==15]
        good = np.zeros(1<<m,dtype=bool)
        good[(Z==2).astype(np.int32)@(1<<np.arange(m,dtype=np.int32))] = True
        for i in range(m):
            V = good.reshape(-1,2,1<<i)
            V[:,1,:] |= V[:,0,:]
        for v in doubles[m][~good[doubles[m]]]:
            x = [0]*6
            for i,h in enumerate(C):
                x[h//4] += (1+((int(v)>>i)&1))*3**(h%4)
            bad.add(min(sortcols(tuple(f[a] for a in x)) for f in tm))
    assert Counter(int(np.count_nonzero(unpack(c))) for c in bad)=={11:33,12:70}
    return sorted(bad)

cores = rebuild()
print("Rebuilt exceptional 21-triple cores:",len(cores),flush=True)

# Exact usage enumeration. A pivot usage is unique modulo 9, and the
# capacity bound 8 makes it unique as an integer. Also enforce length 45,
# not just length 0 mod 9. Return y-3q for fast remainder comparisons.
def usages(q, lights=(), timed=False):
    C = sorted(list(map(int,np.flatnonzero(q)))+list(lights), key=lambda h:-int(q[h]))
    z = q[C]
    B,piv,free = reduce(C,9)
    bases = 3*z[free].astype(np.int64)+3
    strides = np.cumprod(np.r_[1,bases[:-1]])
    total = int(np.prod(bases))
    ys,ids = [],[]
    powers = 3**np.arange(len(free))
    for lo in range(0,total,32768):
        if timed and time.monotonic()-start>273:
            raise TimeoutError
        ix = np.arange(lo,min(lo+32768,total))
        U = ((ix[:,None]//strides)%bases).astype(np.int16)
        P = (-U @ B[:len(piv),free].T)%9
        ok = (U.sum(axis=1)+P.sum(axis=1)==45)&(P<=3*z[piv]+2).all(axis=1)
        if len(piv)<6:
            ok &= ((U @ B[len(piv):,free].T)%9==0).all(axis=1)
        y = np.empty((int(ok.sum()),len(C)),dtype=np.int16)
        y[:,free],y[:,piv] = U[ok],P[ok]
        assert not np.any((y@A[:,C].T)%9)
        ys.append((y-3*z).astype(np.int8))
        ids.append((U[ok]%3)@powers)
    return C,np.concatenate(ys),np.concatenate(ids),free

neg = np.array([(-t)%3+3*((-(t//3))%3) for t in range(9)])
add = np.array([[(t%3+s%3)%3+3*((t//3+s//3)%3) for s in range(9)]
                for t in range(9)])
@lru_cache(None)
def opposite(d):
    return ((-digits(d))%3)@(3**np.arange(d))

# Return an actual avoiding map, or None if EVERY tag map has a witness.
def escape(ids,d):
    if not len(ids):
        return (0,)*d
    G = np.zeros(3**d,dtype=bool)
    G[ids] = True
    if G[0]:
        return None
    G |= G[opposite(d)]
    cuts = [np.flatnonzero(G[n:2*n]) for n in 3**np.arange(d)]
    def dfs(j,rank,val):
        if j==d:
            return ()
        forbidden = np.zeros(9,dtype=bool)
        forbidden[neg[val[cuts[j]]]] = True
        for t in range((2,4,9)[rank]):
            if forbidden[t]:
                continue
            nr = max(rank,2 if t>=3 else int(t!=0))
            tail = dfs(j+1,nr,np.concatenate((val,add[val,t],add[val,neg[t]])))
            if tail is not None:
                return (t,)+tail
        return None
    return dfs(0,0,np.zeros(1,dtype=np.int8))

stats = Counter()
misses = {}
for ci,c in enumerate(cores):
    q = unpack(c)
    C,Y,ix,free = usages(q)
    d,m = len(free),len(C)
    def blocked(mask):
        return escape(ix[mask],d) is None
    if blocked((Y<=0).all(axis=1)):
        stats["blocked_without_any_remainders"] += 1
    else:
        common = blocked((Y<=1).all(axis=1))
        stats["blocked_with_uniform_1" if common else "escaped_uniform_1"] += 1
        for i,j in it.combinations_with_replacement(range(m),2):
            if common and i!=j:
                continue
            ok = (Y[:,i]<=0) if i==j else ((Y[:,i]<=1)&(Y[:,j]<=1))
            if not blocked(ok):
                key = tuple(sorted((C[i],C[j])))
                misses.setdefault(c,set()).add(key)
                yy = Y[ok]%3
                if all(np.any((yy[:,a]==0)&(yy[:,b]==0))
                       for a,b in it.combinations(range(m),2)):
                    stats["escaped_placements_still_block_all_two_marks"] += 1
    if (ci+1)%20==0:
        print("cores tested",ci+1,"unblocked deficit placements",
              sum(map(len,misses.values())),flush=True)
print("Core results:",dict(stats))
print("Unblocked heavy deficit placements:",sum(map(len,misses.values())),
      "on",len(misses),"cores; first:",list(misses.items())[:2],flush=True)

# Only if a heavy core survived: complete to actual length 89. At 13
# occupied cells there are no deficits; at 14 there are exactly two.
# A light cell has capacity 1 or 2. A profile containing a blocked heavy
# subprofile is already decided without testing any lights.
def finish():
    checked = 0
    try:
        for c,bad in misses.items():
            q = unpack(c)
            H = tuple(map(int,np.flatnonzero(q)))
            O = tuple(map(int,np.flatnonzero(q==0)))
            pairs = set(it.combinations_with_replacement(H,2))
            ds = sorted(bad)
            ds += [(i,) for i in H if all(tuple(sorted((i,j))) in bad for j in H)]
            if bad==pairs:
                ds.append(())
            for dh in ds:
                for n in (13,14):
                    nl = n-len(H)
                    dl = 2*n-26-len(dh)
                    if not 0<=dl<=nl:
                        continue
                    for lights in it.combinations(O,nl):
                        C,Y,ix,free = usages(q,lights,timed=True)
                        for ld in it.combinations(lights,dl):
                            rem = np.full(24,2,dtype=np.int16)
                            for h in dh+ld:
                                rem[h] -= 1
                            x = np.zeros(24,dtype=np.int16)
                            x[C] = 3*q[C]+rem[C]
                            assert x.sum()==89 and x.max()<=8
                            tag = escape(ix[(Y<=rem[C]).all(axis=1)],len(free))
                            checked += 1
                            if tag is None:
                                continue
                            tags = np.zeros(24,dtype=np.int16)
                            for j,t in zip(free,tag):
                                tags[C[j]] = t
                            # Independent indexed reachability check: bit l is
                            # set iff some subsequence of length l exists.
                            F = np.zeros((9,)*5+(3,3),dtype=np.uint64)
                            origin = (0,)*7
                            F[origin] = 1
                            for h in C:
                                g = tuple(map(int,A[1:,h]))+(int(tags[h]%3),int(tags[h]//3))
                                for _ in range(int(x[h])):
                                    F |= np.roll(F,g,axis=tuple(range(7)))<<np.uint64(1)
                            assert (int(F[origin])>>45)&1==0
                            print("COUNTEREXAMPLE cell/capacity/tag pair:",
                                  [(h,int(x[h]),int(tags[h]%3),int(tags[h]//3)) for h in C],
                                  "indexed N45 = 0",flush=True)
                            return
    except TimeoutError:
        print("Completion search partial; fully tested",checked,"extensions",flush=True)
        return
    print("Fully tested surviving extensions:",checked,
          "; unexcluded capped length-89 tables on <=14 cells: 0",flush=True)
finish()
```
