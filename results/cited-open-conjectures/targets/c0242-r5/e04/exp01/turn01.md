```python
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import prod
from time import monotonic
import base64, zlib
import numpy as np
from sympy import primerange, nextprime

start = monotonic()
n, m = 8199, 4099
B = [1]
for k in range(m):
    B.append(-B[-1] * (n-k) // (k+1))
D = [b*k*(n-k)//(n*(n-1)) for k,b in enumerate(B)]
T = [(n-2*k)**2 for k in range(m+1)]
primes = list(map(int, primerange(2,n+1)))

def expand(x, cs):
    for c in cs:
        x = np.concatenate((x-c, x, x+c))
    return x

def digits(ids, d):
    out = np.empty((len(ids),d), np.int8)
    for j in range(d):
        out[:,j] = ids % 3 - 1
        ids = ids // 3
    return out

# P lists the surviving assignments on the shared indices. Join its
# extensions to the new strip on BOTH residues, preserving multiplicity.
def join(P, cols, p, work, limit):
    h0 = P.shape[1]
    d = len(cols)-h0
    size, _, h = min((max(len(P)*3**i,3**(d-i)), len(P)*3**i+3**(d-i), i)
                     for i in range(d+1))
    if size > work:
        return None, ("work",size)
    C = np.array(cols,dtype=np.int64).reshape(-1,2)
    s = P @ C[:h0]
    x = expand(s[:,0], C[h0:h0+h,0])
    y = expand(s[:,1], C[h0:h0+h,1])
    need = (-x)%p + p*((-y)%p)
    zero = np.zeros(1,np.int64)
    x = expand(zero, C[h0+h:,0])
    y = expand(zero, C[h0+h:,1])
    have = x%p + p*(y%p)
    order = np.argsort(have)
    keys = have[order]
    lo = np.searchsorted(keys,need,"left")
    hi = np.searchsorted(keys,need,"right")
    lens = hi-lo
    total = int(lens.sum())
    if total > limit:
        return None, ("matches",total)
    ii = np.repeat(np.arange(len(lo)),lens)
    jj = order[np.repeat(lo-(np.cumsum(lens)-lens),lens)+np.arange(total)]
    return np.column_stack((P[ii%len(P)], digits(ii//len(P),h), digits(jj,d-h))), None

# Derive globally forced zeros and signed equalities from sparse Lucas rows.
# D_k=(-1)^k binom(n-2,k-1) is an exact rational combination of the
# original rows because 4n(n-1)D_k=(n^2-(n-2k)^2)B_k.
def small_support(N,p,shift):
    a, pw, dims = N, 1, []
    while a:
        a,r = divmod(a,p)
        dims.append((pw,r))
        pw *= p
    if prod(r+1 for _,r in dims)>88:
        return None
    inds=[0]
    for pw,r in dims:
        inds=[i+j*pw for j in range(r+1) for i in inds]
    return sorted(i+shift for i in inds if i+shift<=m)

rows=[]
for p in primes:
    u=small_support(n,p,0)
    if u is not None:
        rows.append((p,"B,BT",[(k,B[k]%p,(B[k]%p)*(T[k]%p)%p) for k in u]))
    u=small_support(n-2,p,1)
    if u is not None:
        rows.append((p,"D",[(k,D[k]%p,0) for k in u]))
root=list(range(m+1))
sign=[1]*(m+1)
seen=set()
seed_log=[]
while True:
    changed=False
    for p,label,terms in rows:
        agg={}
        for k,b,c in terms:
            i=root[k]
            if i>=0:
                x,y=agg.get(i,(0,0))
                agg[i]=((x+sign[k]*b)%p,(y+sign[k]*c)%p)
        v=sorted(i for i in agg if agg[i]!=(0,0))
        sig=(p,tuple((i,*agg[i]) for i in v))
        if not v or len(v)>21 or sig in seen:
            continue
        seen.add(sig)
        S,err=join(np.empty((1,0),np.int8),[agg[i] for i in v],p,185000,18000)
        if err:
            continue
        assert len(S)>0
        rules={}
        patterns={}
        for j,i in enumerate(v):
            col=S[:,j]
            nz=np.flatnonzero(col)
            if not len(nz):
                rules[i]=(-1,0)
            else:
                s=int(col[nz[0]])
                key=(s*col).tobytes()
                if key in patterns:
                    r,old=patterns[key]
                    rules[i]=(r,old*s)
                else:
                    patterns[key]=(i,s)
        if rules:
            changed=True
            seed_log.append((p,label,len(S),sorted(rules.items())))
            for k,r in enumerate(root):
                if r in rules:
                    root[k],s=rules[r]
                    sign[k]*=s
    if not changed:
        break
print("seed derivations (prime,row,solution count,substitutions):",seed_log,flush=True)
assert all(root[k]==-1 for k in [0,1,4,7,8,911,1822,2733,3644,4099])
assert root[2]==-1 or (root[6]==root[2] and sign[6]==-sign[2])
assert root[3]==-1 or (root[5]==root[3] and sign[5]==-sign[3])

groups={}
for k,i in enumerate(root):
    if i>=0:
        groups.setdefault(i,[]).append((k,sign[k]))
V=sorted(groups)
strips=sorted((n-p,p) for p in primes if p>n//2)
strips.append((m,int(nextprime(n))))
ends=[e for e,p in strips]
@lru_cache(None)
def column(e,p,i):
    b=c=0
    for k,s in groups[i]:
        if k<=e:
            q=s*(B[k]%p)
            b+=q
            c+=q*(T[k]%p)
    return b%p,c%p

cert=bytearray(m+1)  # 0=seed; 1..253=first empty join number; 254=exact; 255=open
unresolved=[]
exact_hits=[]
special=[]
for it,t in enumerate(V):
    if monotonic()-start>235:
        for j in V[it:]:
            cert[j]=255
            unresolved.append((j,"clock"))
        break
    P=np.ones((1,1),np.int8)
    log=[]
    for depth,(e,p) in enumerate(strips[bisect_left(ends,t):],1):
        vv=V[it:bisect_left(V,e+1)]
        cols=[column(e,p,i) for i in vv]
        Q,err=join(P,cols,p,185000,24000)
        if err:
            cert[t]=255
            unresolved.append((t,e,*err))
            break
        P=Q
        log.append((e,len(P)))
        if not len(P):
            cert[t]=depth
            if depth>=5:
                special.append((t,log))
            break
        if e==m:
            survivors=0
            for z in P:
                nz=[(k,int(v)*s) for i,v in zip(vv,z) if v for k,s in groups[i]]
                if sum(B[k]*v for k,v in nz)==sum(B[k]*T[k]*v for k,v in nz)==0:
                    exact_hits.append((t,sorted(nz)))
                    survivors+=1
            if survivors:
                cert[t]=255
                unresolved.append((t,"exact hit",survivors))
            else:
                cert[t]=254
            break
print("certificate histogram:",sorted(Counter(cert).items()))
print("certificate bytes, zlib/base85:",base64.b85encode(zlib.compress(cert,9)).decode())
print("certificate SHA256:",sha256(cert).hexdigest())
print("unresolved (t,endpoint,reason,size):",unresolved)
print("longest completed joins:",sorted(special,key=lambda x:-len(x[1]))[:8])
print("exact nonzero even-moment solutions:",exact_hits)
print("elapsed:",round(monotonic()-start,2))
```
