```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache, reduce
from math import comb
from operator import xor
from time import monotonic
import numpy as np

# Refine the unrestricted joint count: which mod-4 survivors can be
# partitioned into six pairs with differences in one free rank-two kernel?
# Also count the stricter case of six distinct quotient parities.
def sx(xs):
    a = [0]
    for x in xs: a += [v ^ x for v in a]
    return a

planes = [(x,y) for x,y in combinations(range(1,32),2) if y < (x^y)]
assert len(planes) == 155
labels = np.arange(1024)
par = labels >> 5
qpar = []
qmaps = []
for x,y in planes:
    rows = []
    for z in range(1,32):
        if not ((z&x).bit_count()%2 or (z&y).bit_count()%2) and z not in sx(rows):
            rows.append(z)
    assert len(rows)==3
    a = next(z for z in range(32) if (z&x).bit_count()%2 and not (z&y).bit_count()%2)
    b = next(z for z in range(32) if not (z&x).bit_count()%2 and (z&y).bit_count()%2)
    def proj(z):
        return sum(((z&r).bit_count()%2)<<j for j,r in enumerate(rows))
    lo = np.array([proj(z) for z in range(32)],np.uint8)
    carry = np.array([sum((((z&r).bit_count()//2)%2)<<j for j,r in enumerate(rows))
                      for z in range(32)],np.uint8)
    base = (lo[par]<<3) ^ carry[par] ^ lo[labels&31]
    aa = np.array([(int(z)&a).bit_count()%2 for z in par],np.uint8)
    bb = np.array([(int(z)&b).bit_count()%2 for z in par],np.uint8)
    qpar.append(lo)
    for i in range(8):
        for j in range(8):
            qmaps.append(base ^ (aa*i) ^ (bb*j))
qpar = np.array(qpar)
# The 64 post-normalized lifts per plane prescribe the high quotient
# bits on a plane basis, independently. Bit 0..63 names a quotient coset.
tags = np.left_shift(np.uint64(1), np.array(qmaps,dtype=np.uint64).T.copy())
del qmaps

B=(0,1,2,4,8,16); ALL=2**32-1
LO=(0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff)
@lru_cache(120000)
def shift(a,r):
    for k,lo in enumerate(LO):
        if r>>k&1:
            s=1<<k; a=((a&lo)<<s)|((a&(ALL^lo))>>s)
    return a
@lru_cache(40000)
def row(a): return tuple(shift(a,r) for r in range(32))
def marked(cols):
    C=Counter(cols); gl=[]
    for im in permutations(sorted(set(cols)-{0}),4):
        T=sx(im)
        if len(set(T))==16 and Counter(T[x] for x in cols)==C: gl.append(T)
    marks=defaultdict(list)
    for m in combinations(range(10),3):
        marks[min(tuple(sorted(T[cols[i]] for i in m)) for T in gl)].append(m)
    return [(v[0],len(v)) for v in marks.values()]
ids0=np.arange(1<<20,dtype=np.uint32)
HX=np.zeros((16,len(ids0)),dtype=np.uint8)
for k in range(1,16):
    b=k&-k
    HX[k]=HX[k^b]^((ids0>>(5*(b.bit_length()-1)))&31).astype(np.uint8)
g=np.arange(1024,dtype=np.uint16)
P=g>>5
ADD=g[:,None]^g[None,:]^(P[:,None]&P[None,:])
def unpack(a):
    return np.unpackbits(np.ascontiguousarray(a.T,dtype='<u4').view(np.uint8),axis=1,bitorder='little')

total=Counter(); weighted=Counter(); start=monotonic()
for t in [(3,5,6,7),(3,5,6,9),(3,5,9,17),(3,5,10,12)]:
    p=B+t; xx=sx(p)
    D={(d.bit_count()%2,r,d>>6):d for d,r in enumerate(xx)}
    cols=[sum(((D[0,0,1<<j]>>i)&1)<<j for j in range(4)) for i in range(10)]
    p1=[sum(((sum((p[i]>>k)&1 for i in range(10) if d>>i&1)//2)%2)<<k
            for k in range(5)) for d in range(1024)]
    @lru_cache(None)
    def sums(el,n):
        if not 0<=n<=el.bit_count(): return 0
        out=0
        for I in combinations([i for i in range(10) if el>>i&1],n):
            out |= 1<<xx[sum(1<<i for i in I)]
        return out
    strict=np.zeros((155,32,32),np.bool_)
    for ki,qp in enumerate(qpar):
        counts=np.bincount(qp[list(p)],minlength=8)
        for i in range(8):
            for j in range(i,8):
                c=counts.copy(); c[i]+=1; c[j]+=1
                if sorted(c)==[0,0,2,2,2,2,2,2]:
                    strict[ki] |= (((qp[:,None]==i)&(qp[None,:]==j)) |
                                   ((qp[:,None]==j)&(qp[None,:]==i)))
    subtotal=Counter()
    for m,mult in marked(cols):
        med=sum(1<<i for i in m)
        def allowed(j,r,k):
            d=D[j%2,r,k]; w=d.bit_count()+j; el=1023^(d&med)
            return ALL^shift(sums(el,(4-w)//2)|sums(el,(20-w)//2),p1[d]^r)
        A=[allowed(0,0,k) for k in range(16)]
        if min(A)==0 or not A[0]&1: continue
        ids=ids0
        for k in sorted(range(1,16),key=lambda k:A[k].bit_count()):
            ids=ids[((np.uint32(A[k])>>HX[k,ids])&1)!=0]
            if not len(ids): break
        if not len(ids): continue
        h=HX[:,ids]
        def sets(j):
            out=np.full((32,len(ids)),np.uint32(ALL))
            for k in range(16):
                tab=np.array([row(allowed(j,r,k)) for r in range(32)],dtype=np.uint32)
                out &= tab[:,h[k]]
            return unpack(out)
        X=sets(1); Y=sets(2); c=Counter()
        for i in np.flatnonzero(X.any(axis=1)&Y.any(axis=1)):
            a=np.flatnonzero(X[i])
            I,J=np.nonzero(np.triu(Y[i,ADD[a[:,None],a]]))
            if not len(I): continue
            c["unrestricted"]+=len(I)
            H=np.array(p)*32
            H[6:]+=h[[1,2,4,8],i]
            odd=np.bitwise_xor.reduce(tags[H],axis=0)
            z=odd&(odd-np.uint64(1))
            poss=np.flatnonzero((z&(z-np.uint64(1)))==0)
            cover=np.zeros(len(I),np.bool_); six=cover.copy()
            pa,pb=a[I]>>5,a[J]>>5
            for l in range(0,len(poss),32):
                ks=poss[l:l+32]
                bits=tags[a[:,None],ks]
                hits=(bits[I]^bits[J])==odd[ks]
                cover |= hits.any(axis=1)
                six |= (hits&strict[(ks//64)[None,:],pa[:,None],pb[:,None]]).any(axis=1)
            for name,hit in [('pairable',cover),('distinct_parities',six)]:
                if hit.any():
                    c[name+'_heavy']+=1
                    c[name+'_unordered']+=int(hit.sum())
                    c[name+'_diagonal']+=int((hit&(I==J)).sum())
        subtotal.update(c); weighted.update({k:v*mult for k,v in c.items()})
    total.update(subtotal)
    print("orbit",t,dict(subtotal),round(monotonic()-start,1),flush=True)
assert total['unrestricted']==8111450
print("joint mod4, marked representatives",dict(total))
print("joint mod4, all medium markings on each unmarked representative",dict(weighted))

# Independent indexed count on the explicit original sequence, not packets.
# Four paired directions contribute A=y1+y2+y3+x4 (x3=y3, x4=x5).
# The first two signed count differences are fixed modulo 64 by c+h.
def conv(v,w):
    out=[0]*(len(v)+len(w)-1)
    for i,a in enumerate(v):
        for j,b in enumerate(w): out[i+j]+=a*b
    return out
@lru_cache(None)
def weights(d1,d2):
    factors=[]
    for cap,d in [(47,d1),(63,d2),(63,0),(63,0)]:
        factors.append([comb(63,y)*comb(cap,y+d) if 0<=y+d<=cap else 0 for y in range(64)])
    return reduce(conv,factors)
N=Counter()
for c in range(32):
    for h in range(32):
        for d1 in range(-63,48):
            if (d1+8*(c+h))%64: continue
            for d2 in range(-63,64):
                if (d2-8*(c+h))%64: continue
                W=weights(d1,d2)
                for A,w in enumerate(W):
                    if not w: continue
                    b=(-A-h)%64
                    if b>47: continue
                    for L in (64,320):
                        z=L-(2*A+d1+d2+b+c+h)
                        if 0<=z<=38:
                            N[L]+=w*comb(47,b)*comb(38,z)*comb(31,c)*comb(31,h)
print("indexed original N64 and N320",N[64],N[320])
```
