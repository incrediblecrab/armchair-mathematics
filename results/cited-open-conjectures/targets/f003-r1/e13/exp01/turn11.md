```python
from pathlib import Path
from collections import Counter
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

def inv(p): return np.argsort(p).astype(np.int16)
def group(ps): return PermutationGroup([Permutation(p.tolist()) for p in ps])
def power(p,n):
    r = np.arange(len(p),dtype=np.int16)
    while n:
        if n&1: r = r[p]
        n //= 2
        if n: p = p[p]
    return r
def orbits(ps):
    used = np.zeros(len(ps[0]),dtype=bool)
    oo = []
    for r in range(len(used)):
        if used[r]: continue
        q = [r]
        used[r] = True
        for i in q:
            for p in ps:
                j = int(p[i])
                if not used[j]:
                    used[j] = True
                    q.append(j)
        oo.append(np.array(q,dtype=np.int16))
    return oo

packed = [
 [3,2,4,40,1616,32,1088,2176,33587456,1536,1024,2048,69632,679936,540672,32768,65536,655360,1310720,524288,1048576,2097152,12582912,8388608,16809984,33554432],
 [1,22,28,24,16,352,448,384,256,512,16788480,16791552,12288,8192,16384,360448,458752,393216,262144,5767168,7340032,6291456,4194304,8388608,16777216,33558528],
 [2,1,4,32,1024,8,512,2048,32768,64,16,128,65536,524288,131072,256,4096,16384,1048576,8192,262144,2097152,8388608,4194304,50331648,33554432],
 [1,16,8,4,2,256,128,64,32,512,8192,4096,2048,1024,16384,262144,131072,65536,32768,4194304,2097152,1048576,524288,8388608,16777216,33554432]]
tables = []
for g in packed:
    ts = []
    for j in range(0,26,8):
        t = np.zeros(1,dtype=np.uint32)
        for v in g[j:j+8]: t = np.r_[t,t^np.uint32(v)]
        ts.append(t)
    tables.append(ts)
def act(t,v):
    return t[0][v&255]^t[1][v>>8&255]^t[2][v>>16&255]^t[3][v>>24]
seen,layer = {1},np.array([1],dtype=np.uint32)
while len(layer):
    new = set(map(int,np.unique(np.concatenate([act(t,layer) for t in tables]))))-seen
    seen.update(new)
    layer = np.fromiter(new,dtype=np.uint32)
pt = np.array(sorted(seen),dtype=np.uint32)
pp = np.array([np.searchsorted(pt,act(t,pt)) for t in tables],dtype=np.int16)
P = group(pp)
assert P.order()==35942400
ii = np.arange(1755,dtype=np.int16)
rng = np.random.default_rng(140025)
letters = list(pp)+[inv(p) for p in pp]
def rand():
    a = ii
    for j in rng.integers(len(letters),size=36): a = a[letters[j]]
    return a
invol = [p for p in pp if np.array_equal(p[p],ii)]+[pp[1][pp[1]]]
for trial in range(4000):
    w = invol[trial%len(invol)]
    y = rand()
    t = w[inv(y)[invol[rng.integers(len(invol))][y]]]
    if not np.array_equal(t,ii) and np.array_equal(power(t,13),ii): break
else: raise ArithmeticError("D26 not found")
found,cg = {ii.tobytes():ii},[]
for _ in range(100):
    g = rand()
    z = w[inv(g)[w[g]]]
    m = 35942400
    for p in (2,3,5,13):
        while m%p==0 and np.array_equal(power(z,m//p),ii): m//=p
    c = g[power(z,(m-1)//2)] if m%2 else power(z,m//2)
    if c.tobytes() in found: continue
    cg.append(c)
    q = list(found.values())
    for y in q:
        for f in cg:
            v = f[y]
            if v.tobytes() not in found:
                found[v.tobytes()] = v
                q.append(v)
    assert len(found)<=3072
for a in found.values():
    if np.array_equal(a,ii) or not np.array_equal(power(a,3),ii): continue
    if not all(any(np.array_equal(power(y,d),ii) for d in (5,12,13))
               for j in range(1,7) for y in (a[power(t,j)],)): continue
    if group([t,w,a]).order()==7800: break
else: raise ArithmeticError("L2(25) not found")
l2 = [t,w,a]
ranks = [P.coset_rank(Permutation(p.tolist())) for p in l2]
assert all(np.array_equal(P.coset_unrank(r).array_form,p) for r,p in zip(ranks,l2))
print("L2 ranks in deterministic octagon action:",ranks,"base:",P.base,flush=True)
print("Generator images on base:",[p[P.base].tolist() for p in l2],flush=True)

start = np.zeros(1755,dtype=np.uint8)
for o in orbits(l2):
    if len(o)==390: start[o]=1
assert start.sum()==780
blocks,ix,actions = [start],{np.packbits(start).tobytes():0},[]
pis = [inv(p) for p in pp]
for v in blocks:
    row = []
    for p in pis:
        y = v[p]
        k = np.packbits(y).tobytes()
        if k not in ix:
            ix[k]=len(blocks)
            blocks.append(y)
        row.append(ix[k])
    actions.append(row)
assert len(blocks)==2304
acts = np.array(actions,dtype=np.int16).T
blocks = np.array(blocks,dtype=np.uint8)
B,n = 1756,4060
ids = np.arange(n,dtype=np.int16)
H = np.array([np.r_[0,p+1,b+B] for p,b in zip(pp,acts)],dtype=np.int16)
def lift(p):
    z = np.packbits(blocks[:,inv(p)],axis=1)
    return np.r_[0,p+1,np.array([ix[v.tobytes()] for v in z])+B].astype(np.int16)
L = np.array([lift(p) for p in l2])
oo = orbits(L)
bits = ((pt[:,None]>>np.arange(26,dtype=np.uint32))&1).astype(np.uint8)
A = np.zeros((n,n),dtype=np.uint8)
A[0,1:B] = A[1:B,0] = 1
A[1:B,1:B] = (bits@bits[:,list(reversed(range(24)))+[25,24]].T)%2==0
np.fill_diagonal(A,0)
A[B:,1:B],A[1:B,B:] = blocks,blocks.T
A[B,B:] = (blocks@blocks[0].astype(np.int32)==332)
q,seen = [0],{0}
for i in q:
    for p in acts:
        j = int(p[i])
        if j not in seen:
            seen.add(j); q.append(j)
            A[B+j,B+p] = A[B+i,B:]
assert np.array_equal(A,A.T) and np.all(A.sum(axis=1)==1755)
au = [L[0],L[1],L[2][L[2]]]
def options(o):
    r = int(o[0])
    if r in (0,B): return [np.array([B-r],dtype=np.int16)]
    targets = np.concatenate([u for u in oo if len(u)==len(o)])
    targets = targets[(A[0,targets]==A[B,r])&(A[B,targets]==A[0,r])]
    if not len(targets): return []
    pos = np.full(n,-1,dtype=np.int16)
    pos[o] = np.arange(len(o))
    ds = pos[L[:,o]]
    Y = np.empty((len(o),len(targets)),dtype=np.int16)
    Y[0] = targets
    reached = np.zeros(len(o),dtype=bool)
    reached[0] = True
    for i in range(len(o)):
        for j in range(3):
            v = ds[j,i]
            if not reached[v]:
                Y[v] = au[j][Y[i]]; reached[v] = True
    cols = np.arange(len(targets))
    for j in range(3):
        for l in range(0,len(o),64):
            sl = slice(l,l+64)
            cols = cols[np.all(Y[np.ix_(ds[j,sl],cols)]==au[j][Y[sl][:,cols]],axis=0)]
            if not len(cols): return []
    return [Y[:,c].copy() for c in cols if
            len(np.unique(Y[:,c]))==len(o) and np.array_equal(A[r,o],A[Y[0,c],Y[:,c]])]
opts = [options(o) for o in oo]
def extend(assigned,left):
    if not left:
        p = np.empty(n,dtype=np.int16)
        for i,y in assigned.items(): p[oo[i]] = y
        assert np.array_equal(np.sort(p),ids) and np.array_equal(A[np.ix_(p,p)],A)
        return p
    i,*rest = left
    for y in opts[i]:
        if all(y[0] not in v and np.array_equal(A[oo[i][0],oo[j]],A[y[0],v])
               and np.array_equal(A[oo[j][0],oo[i]],A[v[0],y])
               for j,v in assigned.items()):
            assigned[i]=y
            p=extend(assigned,rest)
            if p is not None: return p
            del assigned[i]
swap = extend({},sorted(range(len(oo)),key=lambda i:len(opts[i])))
ru = np.vstack((H,swap))
print("Swap: source and target per L orbit",[(int(o[0]),int(swap[o[0]])) for o in oo],flush=True)

# Rank-three permutation representation: trace of A*g and trace of g split
# the constituents of degrees 783 and 3276. Use exact values at all powers
# to distinguish rational classes; do not identify equal fingerprints yet.
def signatures(x):
    p = ids
    out = []
    while True:
        p = x[p]
        fix = int(np.count_nonzero(p==ids))
        tr = int(A[ids,p].sum())
        a,r = divmod(1755+15*(fix-1)-tr,80)
        assert not r
        out.append((a,fix-1-a))
        if fix==n: break
        assert len(out)<100
    return tuple(out)
fingerprints = {}
rng = np.random.default_rng(409610)
letters = list(ru)+[inv(p) for p in ru]
x = ids
for i in range(3500):
    for j in rng.integers(len(letters),size=12):
        x = letters[j][x]
    k = signatures(x)
    if k not in fingerprints: fingerprints[k]=[x.copy(),0]
    fingerprints[k][1]+=1
print("Distinct rational fingerprints by order (not a completeness claim):",
      sorted(Counter(map(len,fingerprints)).items()),flush=True)
for k,(x,num) in sorted(fingerprints.items(),key=lambda z:(len(z[0]),z[0])):
    m=len(k)
    if m%10==0 or m in (2,5):
        print("order",m,"divisor fingerprints",[(d,*k[d-1]) for d in range(1,m) if m%d==0],
              "sample occurrences",num,flush=True)
```
