```python
from functools import lru_cache
from hashlib import sha256
from itertools import product
from time import monotonic
from collections import Counter
import base64, zlib
import numpy as np
from sympy import primerange, nextprime

# Independent replay: discard all previous signed-class and branch-specific
# deductions. Use only a0=a1=0, consecutive large primes, and one final prime.
n, m = 8199, 4099
B = [1]
for k in range(m):
    B.append(-B[-1]*(n-k)//(k+1))
T = [(n-2*k)**2 for k in range(m+1)]
zero = set()
for p in (911,4099):
    I = [k for k in range(m+1) if B[k]%p and k not in zero]
    A = [a for a in product((-1,0,1), repeat=len(I))
         if sum(v*B[k] for k,v in zip(I,a))%p == 0]
    assert A == [(0,)*len(I)]
    zero.update(I)
    print("seed",p,I,flush=True)
assert {0,1} <= zero
es = sorted((n-int(p),int(p)) for p in primerange(m+1,n+1))
es.append((m,int(nextprime(n))))
start = monotonic()

def digits(ids,d):
    ids = np.asarray(ids)
    A = np.empty((len(ids),d),np.int8)
    for j in range(d):
        A[:,j] = ids%3-1
        ids = ids//3
    return A

def sums(C,p):
    x = np.zeros(1,np.int32)
    y = x.copy()
    for b,c in C:
        x = np.concatenate((x-b,x,x+b))
        y = np.concatenate((y-c,y,y+c))
    return x%p,y%p

class Index:
    def __init__(self,C,p,dense):
        x,y = sums(C,p)
        key = x+p*y
        self.order = np.argsort(key,kind="stable").astype(np.int32)
        self.dense = dense
        if dense:
            self.pos = np.zeros(p*p+1,np.int32)
            np.add.at(self.pos,key+1,1)
            np.cumsum(self.pos,dtype=np.int32,out=self.pos)
        else:
            self.keys = key[self.order]
            self.mask = (1<<min(22,max(7,(4*len(key)).bit_length())))-1
            self.tab = np.zeros(self.mask+1,bool)
            self.tab[key&self.mask] = True

    def lookup(self,need):
        if self.dense:
            lo = self.pos[need]
            mult = self.pos[need+1]-lo
            i = np.flatnonzero(mult)
            lo,mult = lo[i],mult[i]
        else:
            i = np.flatnonzero(self.tab[need&self.mask])
            q = need[i]
            lo = np.searchsorted(self.keys,q,"left")
            mult = np.searchsorted(self.keys,q,"right")-lo
        j = np.repeat(lo-(np.cumsum(mult)-mult),mult)+np.arange(int(mult.sum()))
        return np.repeat(i,mult), self.order[j]

class Budget(Exception):
    pass

def block(t,j0):
    e0,p0 = es[j0]
    w = e0-t+1
    counts = {}
    exact_hits = []
    def tick():
        if monotonic()-start>252:
            raise Budget("clock")
    @lru_cache(None)
    def cols(j):
        e,p = es[j]
        return np.array([(B[k]%p,(B[k]%p)*(T[k]%p)%p)
                         for k in range(t,e+1)],np.int32)
    @lru_cache(5)
    def tail(j,r):
        C = cols(j)
        return Index(C[len(C)-r:],es[j][1],False)
    @lru_cache(12)
    def left(j,w0,h):
        return sums(cols(j)[w0:w0+h],es[j][1])
    def accept(j,P):
        if not len(P):
            return
        tick()
        idx = np.argmax(P[:,:w]!=0,axis=1)
        if j not in counts:
            counts[j] = np.zeros(w,np.int64)
        counts[j] += np.bincount(idx,minlength=w)
        if j+1==len(es):
            for a in P:
                nz = [(t+i,int(v)) for i,v in enumerate(a) if v]
                if not sum(B[k]*v for k,v in nz) and not sum(B[k]*T[k]*v for k,v in nz):
                    exact_hits.append(nz)
            return
        if j-j0>=9:
            raise Budget("depth")
        jj = j+1
        C = cols(jj)
        p = es[jj][1]
        w0 = P.shape[1]
        d = len(C)-w0
        hs = [h for h in range(d+1) if h<=14 and d-h<=14]
        if not hs:
            raise Budget(("large subsequent gap",d))
        h = min(hs,key=lambda i:len(P)*3**i+3**(d-i))
        if len(P)*3**h>90000000:
            raise Budget(("large extension",len(P),d))
        tab = tail(jj,d-h)
        x,y = left(jj,w0,h)
        for off in range(0,len(P),100000):
            U = P[off:off+100000]
            s = U@C[:w0]
            stride = max(1,100000//len(U))
            for a in range(0,len(x),stride):
                v = (-x[a:a+stride,None]-s[:,0])%p
                z = (-y[a:a+stride,None]-s[:,1])%p
                i,r = tab.lookup((v+p*z).ravel())
                if len(i):
                    accept(jj,np.column_stack((U[i%len(U)],digits(a+i//len(U),h),
                                               digits(r,d-h))))
    try:
        C = cols(j0)
        r = min(14,w//2)
        h = min(11,w-r)
        u = w-r-h
        tab = Index(C[u+h:],p0,r>=13 and 3**(w-r)>=14000000)
        x,y = sums(C[u:u+h],p0)
        for a in digits(np.arange(3**u),u):
            tick()
            nz = np.flatnonzero(a)
            if len(nz) and a[nz[0]]<0:
                continue
            s = a@C[:u]
            i,ri = tab.lookup(((-s[0]-x)%p0)+p0*((-s[1]-y)%p0))
            if not len(i):
                continue
            P = np.column_stack((np.broadcast_to(a,(len(i),u)),digits(i,h),digits(ri,r)))
            if not len(nz):
                lab = np.argmax(P!=0,axis=1)
                P = P[P[np.arange(len(P)),lab]==1]
            accept(j0,P)
    except Budget as err:
        return None,str(err),[]
    finally:
        tail.cache_clear()
        left.cache_clear()
        cols.cache_clear()
    # Byte per t: number of consecutive modular rows up to first empty
    # join; 254 means the terminal exact check was required.
    out = []
    for z in range(w):
        j = j0
        while j<len(es) and j in counts and counts[j][z]:
            j += 1
        out.append(j-j0+1 if j<len(es) else 254)
    return out,[(es[j][0],list(map(int,counts[j]))) for j in sorted(counts)],exact_hits

cert = bytearray([255])*(m+1)
cert[:2] = bytes(2)
open_blocks = []
hits = []
t = 2
for j,(e,p) in enumerate(es):
    if e<t:
        continue
    ans,trace,H = block(t,j)
    if ans is None:
        open_blocks.append((t,e,trace))
    else:
        cert[t:e+1] = bytes(ans)
        hits.extend(H)
        if t in (789,2577) or max(ans)>=6:
            print("audit block",t,e,"exclusion depths",ans,"nonempty rows",trace,flush=True)
    t = e+1
    if monotonic()-start>252:
        break
print("independent depth histogram",sorted(Counter(cert).items()))
print("open blocks",open_blocks,"unvisited",list(range(t,m+1))[:1])
print("exact nonzero hits",hits)
print("exclusion-depth certificate",base64.b85encode(zlib.compress(cert,9)).decode())
print("SHA256",sha256(cert).hexdigest(),"elapsed",round(monotonic()-start,2))
```
