```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from time import monotonic

# Scale 8, restricted to the four parity orbits with joint scale-16 survivors.
# Start with heavy-only constraints, retaining the location of the lost packet.
roots=[(3,5,6,7),(3,5,6,9),(3,5,9,17),(3,5,10,12)]
B=(0,1,2,4,8,16); ALL=2**32-1
LO=(0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff)
@lru_cache(120000)
def shift(a,r):
    for k,lo in enumerate(LO):
        if r>>k&1:
            s=1<<k; a=((a&lo)<<s)|((a&(ALL^lo))>>s)
    return a
@lru_cache(60000)
def row(a): return tuple(shift(a,b) for b in range(32))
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
    return [v[0] for v in marks.values()]
ids0=np.arange(1<<20,dtype=np.uint32)
HX=np.zeros((16,len(ids0)),dtype=np.uint8)
for k in range(1,16):
    bit=k&-k
    HX[k]=HX[k^bit]^((ids0>>(5*(bit.bit_length()-1)))&31).astype(np.uint8)
g=np.arange(1024,dtype=np.uint16)
P=g>>5
ADD=g[:,None]^g[None,:]^(P[:,None]&P[None,:])
def unpack(a):
    return np.unpackbits(np.ascontiguousarray(a.T,dtype='<u4').view(np.uint8),axis=1,bitorder='little')

@lru_cache(100000)
def hcount(A):
    if min(A)==0 or not A[0]&1: return 0
    span=[0]; steps=[]
    while len(span)<16:
        h=min((i for i in range(1,16) if i not in span),
              key=lambda i: sum(A[i^j].bit_count() for j in span))
        steps.append(tuple(A[h^j] for j in span))
        span += [h^j for j in span]
    def visit(k,V):
        a=ALL
        for f,v in zip(steps[k],V):
            a &= shift(f,v)
            if not a: return 0
        if k==3: return a.bit_count()
        n=0
        while a:
            z=a&-a; a-=z; b=z.bit_length()-1
            n+=visit(k+1,V+[v^b for v in V])
        return n
    return visit(0,[0])

start=monotonic(); total=Counter()
for t in roots:
    p=B+t; xx=sx(p)
    D={(d.bit_count()%2,r,d>>6):d for d,r in enumerate(xx)}
    code=[D[0,0,k] for k in range(16)]
    cols=[sum(((code[1<<j]>>i)&1)<<j for j in range(4)) for i in range(10)]
    pc=[[sum((p[i]>>k)&1 for i in range(10) if d>>i&1) for k in range(5)] for d in range(1024)]
    p1=[sum(((n>>1)&1)<<k for k,n in enumerate(v)) for v in pc]
    p2=[sum(((n>>2)&1)<<k for k,n in enumerate(v)) for v in pc]
    @lru_cache(None)
    def sums(el,n):
        if not 0<=n<=el.bit_count(): return 0
        out=0
        for I in combinations([i for i in range(10) if el>>i&1],n):
            out |= 1<<xx[sum(1<<i for i in I)]
        return out
    sub=Counter()
    for m in marked(cols):
        med=sum(1<<i for i in m)
        def allowed(j,r,k):
            d=D[j%2,r,k]; w=j+d.bit_count(); el=1023^(d&med)
            return ALL^shift(sums(el,(4-w)//2)|sums(el,(20-w)//2),p1[d]^r)
        A=[allowed(0,0,k) for k in range(16)]
        if min(A)==0 or not A[0]&1: continue
        ids=ids0
        for k in sorted(range(1,16),key=lambda k:A[k].bit_count()):
            ids=ids[((np.uint32(A[k])>>HX[k,ids])&1)!=0]
            if not len(ids): break
        if not len(ids): continue
        h=HX[:,ids]
        def light_sets(j):
            out=np.full((32,len(ids)),np.uint32(ALL))
            for k in range(16):
                tab=np.array([row(allowed(j,r,k)) for r in range(32)],dtype=np.uint32)
                out &= tab[:,h[k]]
            return unpack(out)
        X=light_sets(1); Y=light_sets(2); keep=[]
        for i in np.flatnonzero(X.any(axis=1)&Y.any(axis=1)):
            a=np.flatnonzero(X[i])
            if Y[i,ADD[a[:,None],a]].any(): keep.append(i)
        if not keep: continue
        ids=ids[keep]; h=HX[:,ids]; sub['joint_mod4_heavy']+=len(ids)
        hb=np.zeros_like(h)
        for k in range(1,16):
            b=k&-k
            hb[k]=hb[k^b]^(h[k^b]&h[b])
        # Packet count = delta+2*e+4*a. For fixed delta,e, "a" is a
        # subset of eligible heavies. Tabulate the values forbidden to c_delta.
        base=np.full((16,len(ids)),np.uint32(ALL))
        losses=[base.copy() for i in range(10)]
        for k,d in enumerate(code):
            w=d.bit_count()
            mid=p1[d]^h[k]
            high=p2[d]^hb[k]^(p1[d]&h[k])
            def getrow(lost):
                f=np.zeros(len(ids),np.uint32)
                bit=(1<<lost) if lost>=0 and d&(1<<lost) else 0
                for ek in range(16):
                    rows=[]
                    for r in range(32):
                        e=D[((8-w)//2)%2,r,ek]
                        el=1023^(e&med)
                        if bit and ((bit&med) or (bit&e)): el &= ~bit
                        nj=(8-w-2*e.bit_count())//4
                        mask=sums(el,nj)|sums(el,nj+8)
                        rows.append(row(shift(mask,p1[e]^r)))
                    f |= np.array(rows,dtype=np.uint32)[mid,high^h[ek]]
                return ~f
            base[k]=getrow(-1)
            for i in range(10): losses[i][k]=getrow(i) if d>>i&1 else base[k]
        one=Counter()
        for i,arr in enumerate([base]+losses,-1):
            good=np.flatnonzero((arr!=0).all(axis=0)&((arr[0]&1)!=0))
            tag='base' if i==-1 else 'medium' if i in m else 'high'
            for j in good:
                n=hcount(tuple(map(int,arr[:,j])))
                if n:
                    one[tag+'_prefixes']+=1
                    one[tag+'_mod8_lifts']+=n
        sub.update(one)
        if one: print("nonempty",t,m,dict(one),flush=True)
    total.update(sub)
    print("orbit",t,dict(sub),"seconds",round(monotonic()-start,1),flush=True)
assert total['joint_mod4_heavy']==4144
print("total",dict(total))
```
