```python
from itertools import combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
import base64, struct, zlib
import numpy as np

a, b = (1,1,1,2,3), (1,1,1,2,4)
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z
def weights(w):
    return [sum(w[i] for i in bits(m)) for m in range(1 << len(w))]
wa, wb, wt = weights(a), weights(b), weights(a+b)
def forest(P,hr,hc):
    par = list(range(17))
    def root(i):
        while par[i] != i:
            i = par[i]
        return i
    for i in bits(hr):
        for j in bits(P[i] & hc):
            for u in range(sum(a[:i]),sum(a[:i+1])):
                for v in range(8+sum(b[:j]),8+sum(b[:j+1])):
                    x,y = root(u),root(v)
                    if x == y:
                        return False
                    par[x] = y
    return True

masks = [m for m in range(32) if wb[m] >= 4]
col = [tuple(m>>j & 1 for j in range(5)) for m in range(32)]
last = [(s,t,tuple(2*x+3*y for x,y in zip(col[s],col[t]))) for s in masks for t in masks]
rows = {}
for d in combinations_with_replacement(masks,3):
    prefix = tuple(map(sum,zip(*(col[m] for m in d))))
    perms = set(permutations(d))
    for s,t,k in last:
        deg = tuple(x+y for x,y in zip(prefix,k))
        if min(deg)<4:
            continue
        P = d+(s,t)
        hr = sum(1<<i for i in range(5) if wb[P[i]]>4)
        hc = sum(1<<j for j in range(5) if deg[j]>4)
        if not forest(P,hr,hc):
            continue
        for p in perms:
            T = p+(s,t)
            h = sum(1<<i for i in range(5) if wb[T[i]]>4)
            rows[sum(m<<(5*i) for i,m in enumerate(T))] = (h,hc,sum(a[i]*wb[T[i]] for i in range(5)))
codes = np.array(sorted(rows),dtype=np.uint32)
N = len(codes)
assert N == 8088
HR,HC,E = np.array([rows[int(p)] for p in codes]).T
perm = []
for r in permutations(range(3)):
    r = r+(3,4)
    for c in permutations(range(3)):
        c = c+(3,4)
        lut = np.array([sum(1<<c[j] for j in bits(m)) for m in range(32)],dtype=np.uint32)
        d = sum(lut[(codes>>(5*i))&31] << (5*r[i]) for i in range(5))
        idx = np.searchsorted(codes,d)
        assert np.array_equal(codes[idx],d)
        perm.append(idx)
perm = np.array(perm)
rep = perm.min(axis=0)
reps = np.flatnonzero(rep==np.arange(N))

def pack(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
@lru_cache(None)
def zero(rect):
    return pack((codes & rect)==0)
rect = [[sum(c<<(5*i) for i in bits(r)) for c in range(32)] for r in range(32)]
def sub(m):
    t = m
    while True:
        yield t
        if not t:
            break
        t = (t-1)&m
def cuts(rest, budget):
    for S in sub(rest):
        if wt[S]<=budget:
            free = rest^S
            for L in sub(free):
                yield L, free^L
def rectangles(L,R):
    return rect[L&31][R>>5],rect[R&31][L>>5]

# A non-endpoint bag may be put wholly on either side it already meets;
# a bag meeting neither side must be deleted. For a sole crossing u->v,
# all extra clones of u go to R or S, and all extra clones of v to L or S.
def compile_cuts(pairs):
    d = sorted({(x,y) for x,y in pairs if zero(y) and zero(x)})
    return np.array([x for x,y in d],dtype=np.uint32),[zero(y) for x,y in d]
conn = compile_cuts(rectangles(L,R) for L,R in cuts(1023,3) if L and R)
crit = {}
for i in range(5):
    for j in range(5):
        u,v,e = 1<<i,1<<(5+j),1<<(5*i+j)
        cs = []
        for uR,du in ([(0,0)] if a[i]==1 else [(0,a[i]-1),(u,0)]):
            for vL,dv in ([(0,0)] if b[j]==1 else [(0,b[j]-1),(v,0)]):
                for L,R in cuts(1023^u^v,3-du-dv):
                    x,y = rectangles(L|u|vL,R|v|uR)
                    assert x&e
                    cs.append((x^e,y))
        crit[i,j] = compile_cuts(cs)

def union_hits(P, compiled):
    x,ys = compiled
    q = 0
    for ix in np.flatnonzero((x&P)==0):
        q |= ys[ix]
    return q
succ = np.zeros((N,N),dtype=np.uint8)
WA,WB = np.array(wa),np.array(wb)
for idx in reps:
    P = int(codes[idx])
    h,c,_ = rows[P]
    qs = pack(WA[h|HR]+WB[c|HC]==9) & ~union_hits(P,conn)
    for i in bits(h):
        for j in bits((P>>(5*i)) & c):
            if qs:
                qs &= union_hits(P,crit[i,j])
    ok = np.unpackbits(np.frombuffer(qs.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                       bitorder="little")[:N]
    for g in range(36):
        succ[perm[g,idx],perm[g]] = ok

allseeds = []
labelled = 0
for i in reps:
    js = np.flatnonzero(succ[i] & succ[:,i])
    labelled += len(set(perm[:,i]))*len(js)
    for j in js:
        # Simultaneous permutations of equal singleton bags, and arc reversal.
        key = min((min(x,y),max(x,y)) for x,y in zip(perm[:,i],perm[:,j]))
        if (i,j)==key:
            allseeds.append((int(codes[i]),int(codes[j])))
known = (sum(x<<(5*i) for i,x in enumerate((11,20,21,20,11))),
         sum(x<<(5*i) for i,x in enumerate((11,11,22,11,20))))
ii,jj = (np.searchsorted(codes,x) for x in known)
assert succ[ii,jj] and succ[jj,ii]
arcs = Counter(rows[p][2]+rows[q][2] for p,q in allseeds)
print("one-direction orbits / ordered labelled certified pairs / seed orbits:",
      len(reps),labelled,len(allseeds))
print("seed orbits by arc count:",sorted(arcs.items()))
blob = zlib.compress(b"".join(struct.pack("<II",*s) for s in allseeds),9)
print("seed encoding: little-endian pairs of uint32; bit 5*i+j = bag entry (i,j); Q transposed")
if len(blob)<11000:
    print("ALL SEEDS (base85/zlib):",base64.b85encode(blob).decode())
else:
    for m in sorted(arcs):
        print("first five at",m,[s for s in allseeds if sum(rows[x][2] for x in s)==m][:5])
```
