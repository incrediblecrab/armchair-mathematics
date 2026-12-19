```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="kalai15_three_stars_"))
print("WORK", work, flush=True)
src = r'''
import hashlib
from functools import cache
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

P = Path(__file__).parent
N = 15
MASK = (1 << 45) - 1
WRAP = sum(1 << (15*k + 14) for k in range(6))
E0, E1 = 1 << 14, 1
CASES = [(d,s) for d in range(2,8) for s in range(15)
         if s <= (1-s-d)%15 and not (d == 2 and s in (0,14))]
assert len(CASES) == 47

def edge(i,j):
    d = j-i
    if d > 7:
        i,d = j,15-d
    return 0 if d < 2 else 1 << ((d-2)*15+i)

def rot(t):
    return ((t & ~WRAP) << 1) | ((t & WRAP) >> 14)

def prepare():
    @cache
    def tri(i,j):
        if j-i <= 1:
            return (0,)
        ans = []
        for k in range(i+1,j):
            extra = edge(i,k) | edge(k,j)
            right = tri(k,j)
            for x in tri(i,k):
                y = x | extra
                ans.extend(y | z for z in right)
        return tuple(ans)
    ts = tri(0,14)
    tri.cache_clear()
    assert len(ts) == 742900 and len(set(ts)) == len(ts)
    assert all(t.bit_count() == 12 for t in ts)
    aa = [t for t in ts if t & E0]
    bb = [rot(t) for t in aa]
    assert len(aa) == 208012 and set(bb) == {t for t in ts if t & E1}
    assert all(not (a & b) for a,b in zip(aa,bb))
    bins = [a|b for a,b in zip(aa,bb)]
    for name,seq in [('t',ts),('u',bins)]:
        np.save(P/(name+'0.npy'), np.fromiter((x&MASK for x in seq),np.uint64,len(seq)))
        np.save(P/(name+'1.npy'), np.fromiter((x>>45 for x in seq),np.uint64,len(seq)))

def load():
    global t0,t1,u0,u1
    t0,t1,u0,u1 = [np.load(P/(f+'.npy'),mmap_mode='r')
                    for f in ('t0','t1','u0','u1')]

def instance(d,s):
    j = (d-2)*15+s
    t,u = (t0,u0) if j<45 else (t1,u1)
    bit = np.uint64(1 << (j%45))
    q = np.flatnonzero(((t & bit)!=0) & ((t0 & (E0|E1))==0))
    r = np.flatnonzero((u & bit)==0)
    return q,r

def path(d,s):
    return P / ('match_%d_%02d.npy' % (d,s))

def check(q,r,mat):
    k = mat >= 0
    z,b = q[k],mat[k]
    assert len(np.unique(b)) == len(b) and np.isin(b,r).all()
    assert not np.any((t0[z]&u0[b]) | (t1[z]&u1[b]))
    return len(z)

def blockpass(q,r,mat,rng,block):
    rows = rng.permutation(np.flatnonzero(mat < 0))
    if not len(rows):
        return
    used = np.zeros(len(u0),dtype=bool)
    used[mat[mat>=0]] = True
    cols = rng.permutation(r[~used[r]])
    groups = (len(rows)+block-1)//block
    cols = cols[:groups*max(1024,3*block)]
    for i in range(groups):
        x = rows[len(rows)*i//groups:len(rows)*(i+1)//groups]
        b = cols[len(cols)*i//groups:len(cols)*(i+1)//groups]
        if not len(b):
            continue
        z = q[x]
        adj = ((t0[z,None] & u0[b]) | (t1[z,None] & u1[b])) == 0
        m = maximum_bipartite_matching(csr_matrix(adj),perm_type='column')
        ok = m>=0
        mat[x[ok]] = b[m[ok]]
'''
(work / "experiment.py").write_text(src)
import sys
sys.path.insert(0,str(work))
import experiment as e
import numpy as np

start = time.monotonic()
e.prepare()
e.load()
print("Verified 742900 distinct 12-chord triangulations and 208012 disjoint rotation bins.",
      "Columns below: chord (start,length), |Q|, eligible bins, unmatched after each pass, certificate digest.",
      flush=True)
for d,s in e.CASES:
    q,r = e.instance(d,s)
    mat = np.full(len(q),-1,dtype=np.int32)
    rng = np.random.default_rng(20261202+100*d+s)
    counts = []
    for block in (128,256,512):
        e.blockpass(q,r,mat,rng,block)
        counts.append(int(np.count_nonzero(mat<0)))
        if not counts[-1]:
            break
    assert e.check(q,r,mat) == len(q)-counts[-1]
    np.save(e.path(d,s),mat)
    digest = e.hashlib.sha256(mat.astype('<i4').tobytes()).hexdigest()[:16]
    print((s,d),len(q),len(r),counts,digest,flush=True)
    if time.monotonic()-start > 225:
        print("Checkpoint at", (s,d),flush=True)
        break
print("Elapsed seconds",round(time.monotonic()-start,1),flush=True)
```
