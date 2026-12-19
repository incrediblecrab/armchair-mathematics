```python
from pathlib import Path
from collections import Counter
import tempfile
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

work = Path("ru-cyclic-osjsb1zs")
same = np.array_equal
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
    result = []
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
        result.append(np.array(q,dtype=np.int16))
    return result

if not (work/"blocks0.npz").is_file():
    work = Path(tempfile.mkdtemp(prefix="ru-cyclic-",dir="."))
    gs = np.array([
        [3,2,4,40,1616,32,1088,2176,33587456,1536,1024,2048,69632,679936,540672,32768,65536,655360,1310720,524288,1048576,2097152,12582912,8388608,16809984,33554432],
        [1,22,28,24,16,352,448,384,256,512,16788480,16791552,12288,8192,16384,360448,458752,393216,262144,5767168,7340032,6291456,4194304,8388608,16777216,33558528],
        [2,1,4,32,1024,8,512,2048,32768,64,16,128,65536,524288,131072,256,4096,16384,1048576,8192,262144,2097152,8388608,4194304,50331648,33554432],
        [1,16,8,4,2,256,128,64,32,512,8192,4096,2048,1024,16384,262144,131072,65536,32768,4194304,2097152,1048576,524288,8388608,16777216,33554432]],dtype=np.uint32)
    def table(g):
        ans = []
        for j in range(0,26,8):
            t = np.zeros(1,dtype=np.uint32)
            for x in g[j:j+8]: t = np.r_[t,t^x]
            ans.append(t)
        return ans
    def act(t,v):
        return t[0][v&255]^t[1][v>>8&255]^t[2][v>>16&255]^t[3][v>>24]
    tables = [table(g) for g in gs]
    seen = {1}
    layer = np.array([1],dtype=np.uint32)
    while len(layer):
        new = set(map(int,np.unique(np.concatenate([act(t,layer) for t in tables]))))-seen
        seen.update(new)
        layer = np.fromiter(new,dtype=np.uint32)
    pt = np.array(sorted(seen),dtype=np.uint32)
    assert len(pt)==1755
    pp = np.array([np.searchsorted(pt,act(t,pt)) for t in tables],dtype=np.int16)
    ii = np.arange(1755,dtype=np.int16)
    rng = np.random.default_rng(140025)
    letters = list(pp)+[inv(p) for p in pp]
    def rand():
        a = ii
        for j in rng.integers(len(letters),size=36): a = a[letters[j]]
        return a
    invol = [p for p in pp if same(p[p],ii)]+[pp[1][pp[1]]]
    for trial in range(4000):
        w = invol[trial%len(invol)]
        y = rand()
        t = w[inv(y)[invol[rng.integers(len(invol))][y]]]
        if not same(t,ii) and same(power(t,13),ii): break
    else: raise ArithmeticError("D26 not found")
    found,cg = {ii.tobytes():ii},[]
    for _ in range(100):
        g = rand()
        z = w[inv(g)[w[g]]]
        m = 35942400
        for p in (2,3,5,13):
            while m%p==0 and same(power(z,m//p),ii): m//=p
        c = g[power(z,(m-1)//2)] if m%2 else power(z,m//2)
        if c.tobytes() in found: continue
        assert same(c[w],w[c])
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
        if same(a,ii) or not same(power(a,3),ii): continue
        if not all(any(same(power(y,d),ii) for d in (5,12,13))
                   for j in range(1,7) for y in (a[power(t,j)],)): continue
        if group([t,w,a]).order()==7800: break
    else: raise ArithmeticError("L2(25) not found")
    l2 = [t,w,a]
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
        assert len(blocks)<=2304
    acts = np.array(actions,dtype=np.int16).T
    blocks = np.array(blocks,dtype=np.uint8)
    assert blocks.shape==(2304,1755)
    np.savez_compressed(work/"ree.npz",pt=pt,pp=pp,gs=gs)
    np.savez_compressed(work/"l2.npz",l2=l2)
    np.savez_compressed(work/"blocks0.npz",blocks=blocks,acts=acts)
else:
    with np.load(work/"ree.npz",allow_pickle=False) as f: pt,pp = f["pt"],f["pp"]
    with np.load(work/"l2.npz",allow_pickle=False) as f: l2 = f["l2"]
    with np.load(work/"blocks0.npz",allow_pickle=False) as f: blocks,acts = f["blocks"],f["acts"]

# Number the Ru vertices as infinity, 1755 octagon points, then 2304 blocks.
B = 1756
n = 4060
ids = np.arange(n,dtype=np.int16)
H = np.array([np.r_[np.int16(0),p+1,b+B] for p,b in zip(pp,acts)],dtype=np.int16)
bits = ((pt[:,None]>>np.arange(26,dtype=np.uint32))&1).astype(np.uint8)
dual = list(reversed(range(24)))+[25,24]
local = (bits@bits[:,dual].T)%2==0
np.fill_diagonal(local,False)
print("Local valencies:",np.unique(local.sum(axis=1)).tolist(),flush=True)
assert np.all(local.sum(axis=1)==730)
A = np.zeros((n,n),dtype=np.uint8)
A[0,1:B] = A[1:B,0] = 1
A[1:B,1:B] = local
A[B:,1:B] = blocks
A[1:B,B:] = blocks.T
common = blocks@blocks[0].astype(np.int32)
A[B,B:] = (common==332)
q,seen = [0],{0}
for i in q:
    for p in acts:
        j = int(p[i])
        if j not in seen:
            seen.add(j)
            q.append(j)
            A[B+j,B+p] = A[B+i,B:]
assert len(q)==2304 and same(A,A.T) and np.all(A.sum(axis=1)==1755)
for p in H: assert same(A[np.ix_(p,p)],A)
for r in (0,1,B):
    co = A@A[r].astype(np.int32)
    assert co[r]==1755 and np.all(co[A[r]==1]==730)
    assert np.all(co[(A[r]==0)&(ids!=r)]==780)
print("Verified Ru graph parameters (4060,1755,730,780).",flush=True)

# A swap of infinity and block 0 normalizes their common L2(25).
# Up to an inner automorphism its action takes (t,w,a) to (t^k,w,a^j):
# the Sylow 13 is cyclic, its dihedral reflections are conjugate, and
# the centralizer of w in L2(25) has just two elements of order three.
bi = {np.packbits(b).tobytes():j for j,b in enumerate(blocks)}
def lift(p):
    blockact = [bi[v.tobytes()] for v in np.packbits(blocks[:,inv(p)],axis=1)]
    return np.r_[0,p+1,np.array(blockact)+B].astype(np.int16)
L = np.array([lift(p) for p in l2])
assert np.all(L[:,B]==B)
oo = orbits(L)
print("L2(25) orbits:",[len(o) for o in oo],flush=True)

def options(o,aut):
    r = int(o[0])
    if r in (0,B):
        return [np.array([B-r],dtype=np.int16)]
    targets = np.concatenate([u for u in oo if len(u)==len(o)])
    targets = targets[(A[0,targets]==A[B,r])&(A[B,targets]==A[0,r])]
    if not len(targets): return []
    pos = np.full(n,-1,dtype=np.int16)
    pos[o] = np.arange(len(o))
    ds = pos[L[:,o]]
    assert np.all(ds>=0)
    Y = np.empty((len(o),len(targets)),dtype=np.int16)
    Y[0] = targets
    reached = np.zeros(len(o),dtype=bool)
    reached[0] = True
    for i in range(len(o)):
        assert reached[i]
        for j in range(3):
            v = ds[j,i]
            if not reached[v]:
                Y[v] = aut[j][Y[i]]
                reached[v] = True
    cols = np.arange(len(targets))
    for j in range(3):
        for l in range(0,len(o),64):
            sl = slice(l,l+64)
            cols = cols[np.all(Y[np.ix_(ds[j,sl],cols)]==
                               aut[j][Y[sl][:,cols]],axis=0)]
            if not len(cols): return []
    return [Y[:,c].copy() for c in cols if
            len(np.unique(Y[:,c]))==len(o) and same(A[r,o],A[Y[0,c],Y[:,c]])]

def extend(assigned,left,opts):
    if not left:
        p = np.empty(n,dtype=np.int16)
        for i,y in assigned.items(): p[oo[i]] = y
        assert same(np.sort(p),ids) and same(A[np.ix_(p,p)],A)
        return p
    i,*rest = left
    r = oo[i][0]
    for y in opts[i]:
        if all(y[0] not in v and same(A[r,oo[j]],A[y[0],v])
               and same(A[oo[j][0],oo[i]],A[v[0],y])
               for j,v in assigned.items()):
            assigned[i]=y
            p=extend(assigned,rest,opts)
            if p is not None: return p
            del assigned[i]
    return None

swap = None
for k in range(1,7):
    for j in (1,2):
        au = [power(L[0],k),L[1],power(L[2],j)]
        opts = []
        for o in oo:
            opts.append(options(o,au))
            if not opts[-1]: break
        if len(opts)==len(oo) and all(opts):
            swap = extend({},sorted(range(len(oo)),key=lambda i:len(opts[i])),opts)
        if swap is not None:
            print("Swap found at (k,j) =",k,j,flush=True)
            break
    if swap is not None: break
assert swap is not None and swap[0]==B and swap[B]==0
ru = np.vstack((H,swap))
assert list(map(len,orbits(ru)))==[4060]
np.savez_compressed(work/"ru.npz",gens=ru,L=L,A=A)
print("Ru generators and graph saved:",work/"ru.npz",flush=True)
order = int(group(ru).order())
print("Certified permutation group order:",order,flush=True)
assert order==145926144000==4060*35942400
```
