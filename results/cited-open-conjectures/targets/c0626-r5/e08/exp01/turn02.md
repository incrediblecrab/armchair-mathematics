```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from time import monotonic

# Unrestricted lights: both parities range over all 32 possibilities and
# the lifts may coincide. Count on the SAME normalized heavy assignment.
# The other three heavy parity orbits had zero heavy survivors in turn 1.
roots = [(3,5,6,7),(3,5,6,9),(3,5,6,24),(3,5,9,17),(3,5,9,18),
         (3,5,9,30),(3,5,10,12),(3,5,10,20),(3,5,10,28)]
B = (0,1,2,4,8,16)
ALL = 2**32-1
LO = (0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff)
@lru_cache(120000)
def shift(a,r):
    for k,lo in enumerate(LO):
        if r>>k&1:
            s=1<<k
            a=((a&lo)<<s)|((a&(ALL^lo))>>s)
    return a
@lru_cache(50000)
def row(a):
    return [shift(a,b) for b in range(32)]
def sx(p):
    z=[0]
    for v in p: z += [v^a for a in z]
    return z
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
    bit=k&-k
    HX[k]=HX[k^bit]^((ids0>>(5*(bit.bit_length()-1)))&31).astype(np.uint8)
# Encode a mod-4 label by 32*parity + high bits. Componentwise addition.
g=np.arange(1024,dtype=np.uint16)
P=g>>5
ADD=g[:,None]^g[None,:]^((P[:,None]&P[None,:]))
def unpack(a):
    a=np.ascontiguousarray(a.T,dtype='<u4')
    return np.unpackbits(a.view(np.uint8),axis=1,bitorder='little')

start=monotonic()
tot=Counter(); weighted=Counter()
for t in roots:
    p=B+t
    xx=sx(p)
    # D[j parity,r,k] = unique heavy odd mask of parity j, XOR r,
    # and specified mask k on the four non-basis heavies.
    D={}
    for d,r in enumerate(xx):
        D[d.bit_count()%2,r,d>>6]=d
    assert len(D)==1024
    cols=[sum(((D[0,0,1<<j]>>i)&1)<<j for j in range(4)) for i in range(10)]
    carry=[sum(((sum((p[i]>>k)&1 for i in range(10) if d>>i&1)
                  +((xx[d]>>k)&1))//2%2)<<k for k in range(5)) for d in range(1024)]
    @lru_cache(None)
    def sums(el,n):
        if not 0<=n<=el.bit_count(): return 0
        mask=0
        for I in combinations([i for i in range(10) if el>>i&1],n):
            mask |= 1<<xx[sum(1<<i for i in I)]
        return mask
    subtotal=Counter()
    for m,mult in marked(cols):
        med=sum(1<<i for i in m)
        def allowed(j,r,k):
            d=D[j%2,r,k]
            w=j+d.bit_count()
            el=1023^(d&med)
            f=sums(el,(4-w)//2)|sums(el,(20-w)//2)
            return ALL^shift(f,carry[d])
        A=[allowed(0,0,k) for k in range(16)]
        if not A[0]&1 or min(A)==0: continue
        ids=ids0
        for k in sorted(range(1,16),key=lambda k:A[k].bit_count()):
            ids=ids[((np.uint32(A[k])>>HX[k,ids])&1)!=0]
            if not len(ids): break
        if not len(ids): continue
        hh=HX[:,ids]
        def light_sets(j):
            # For j=2, r is the XOR of the two light parities, and
            # we test the high bits of their SUM, including the carry.
            out=np.full((32,len(ids)),np.uint32(ALL))
            for k in range(16):
                tab=np.array([row(allowed(j,r,k)) for r in range(32)],dtype=np.uint32)
                out &= tab[:,hh[k]]
            return unpack(out)
        X=light_sets(1); Y=light_sets(2)
        c=Counter(heavy=len(ids),marks=1)
        for i in np.flatnonzero(X.any(axis=1)):
            a=np.flatnonzero(X[i])
            c['heavy_with_single']+=1
            c['single_labels']+=len(a)
            if not Y[i].any(): continue
            hits=Y[i,ADD[a[:,None],a]]
            n=int(hits.sum())
            if not n: continue
            diag=int(np.trace(hits))
            c['heavy_with_joint']+=1
            c['joint_ordered']+=n
            c['joint_diagonal']+=diag
            c['joint_unordered']+=(n+diag)//2
        subtotal.update(c)
        weighted.update({k:v*mult for k,v in c.items()})
    tot.update(subtotal)
    print(t,dict(subtotal),round(monotonic()-start,1),flush=True)
assert tot['heavy']==95984 and weighted['heavy']==2528074
assert 2*tot['joint_unordered']==tot['joint_ordered']+tot['joint_diagonal']
print("SUM (one representative per marked heavy template)",dict(tot))
print("SUM (all 120 medium triples per unmarked representative)",dict(weighted))
```
