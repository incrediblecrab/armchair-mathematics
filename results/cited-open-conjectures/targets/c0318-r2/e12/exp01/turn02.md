```python
import ctypes
import hashlib
import shutil
import subprocess
import time
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

work = Path("kalai16-fan-__pxg5dj").resolve()
T = np.load(work / "triang.npy", mmap_mode="r")
seed_owner = np.load(work / "fan-owner.npy", mmap_mode="r")
chords = [(i, j) for i in range(16) for j in range(i + 2, 16) if (i, j) != (0, 15)]
bit = {e: k for k, e in enumerate(chords)}

def has(e):
    k = bit[e]
    return (T[:, k // 64] & np.uint64(1 << (k % 64))) != 0

def ids(x):
    return np.flatnonzero(x).astype(np.int32)

A, B = has((0, 2)), has((0, 14))
pool = ~has((1, 15))
C, L, R, D = map(ids, (A & B, A & ~B, B & ~A, pool & ~A & ~B))
M = len(C) + len(L)
assert np.array_equal(seed_owner[C], np.arange(len(C)))
assert np.array_equal(seed_owner[L], np.arange(len(C), M))

# Count compatible seeds exactly, then unrank compatible seeds directly.
# Common seeds delete tips 1 and 15. Exclusive left seeds delete tip 1;
# forbidding (0,14) removes exactly the final root-split block of their ranks.
src = r"""
#include <cstdint>
using U = uint64_t;
struct Mask { U a,b; };
struct Query {
    int n, all[16]{}, off[16][16]{}, w[16][16]{};
    const Mask *forbid;
    bool exclusive;
    Query(int m,const Mask *p,bool ex):n(m),forbid(p),exclusive(ex) {
        all[1]=1;
        for(int d=2;d<n;d++){
            int t=0;
            for(int s=1;s<d;s++){
                off[d][s]=t;
                t+=all[s]*all[d-s];
            }
            all[d]=t;
        }
    }
    int count(Mask x){
        for(int i=0;i<n-1;i++) w[i][i+1]=1;
        for(int d=2;d<n;d++) for(int i=0;i+d<n;i++){
            int j=i+d, t=0;
            Mask p=forbid[i*16+j];
            if(!(exclusive && i==0 && j==n-2) && !((p.a&x.a)|(p.b&x.b))){
                for(int k=i+1;k<j;k++) t+=w[i][k]*w[k][j];
            }
            w[i][j]=t;
        }
        return w[0][n-1];
    }
    int lift(int i,int j,int q) const {
        if(j-i<=2) return 0;
        for(int k=i+1;k<j;k++){
            int b=w[k][j], v=w[i][k]*b;
            if(q>=v){q-=v;continue;}
            return off[j-i][k-i]+lift(i,k,q/b)*all[j-k]+lift(k,j,q%b);
        }
        return -10000000;
    }
};
static U rand64(U &s){
    U z=(s+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
extern "C" void sample(int N,const Mask* x,const Mask* p,const Mask* q,
                       int common,int K,int* degree,int* cols,U seed){
    Query c(14,p,false), e(15,q,true);
    for(int i=0;i<N;i++){
        int nc=c.count(x[i]), ne=e.count(x[i]);
        degree[2*i]=nc;degree[2*i+1]=ne;
        int ke=ne ? (nc ? K*3/4 : K) : 0;
        for(int j=0;j<K;j++){
            bool pair=j<ke;
            int a=pair?j:j-ke, b=pair?ke:K-ke, num=pair?ne:nc;
            if(!num){cols[i*K+j]=-1;continue;}
            int lo=(int)((int64_t)a*num/b), hi=(int)((int64_t)(a+1)*num/b);
            int rank=lo+(hi>lo ? rand64(seed)%(hi-lo):0);
            cols[i*K+j]=pair ? common+e.lift(0,14,rank) : c.lift(0,13,rank);
        }
    }
}
"""
(work / "seedquery.cc").write_text(src)
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler, "C++ compiler unavailable"
subprocess.run([compiler, "-O3", "-std=c++11", "-shared", "-fPIC",
                str(work / "seedquery.cc"), "-o", str(work / "seedquery.so")], check=True)

f = {0: 2, **{j: j + 1 for j in range(2, 14)}, 14: 0, 15: 1}
def forbidden(vertices, paired):
    out = np.zeros((16, 16, 2), np.uint64)
    for i, u in enumerate(vertices):
        for j in range(i+2, len(vertices)):
            if (i, j) == (0, len(vertices)-1):
                continue
            v = vertices[j]
            es = [(u, v)]
            if paired:
                es.append(tuple(sorted((f[u], f[v]))))
            for e in es:
                k = bit[e]
                out[i,j,k//64] |= np.uint64(1 << (k%64))
    return out

p = forbidden([0, *range(2,15)], False)
q = forbidden([0, *range(2,16)], True)
U = np.empty((M,2), np.uint64)
U[:len(C)] = T[C]
U[len(C):] = T[L]
U[seed_owner[R]] |= T[R]
lib = ctypes.CDLL(str(work / "seedquery.so"))
P = ctypes.c_void_p
lib.sample.argtypes = [ctypes.c_int,P,P,P,ctypes.c_int,ctypes.c_int,P,P,ctypes.c_uint64]
lib.sample.restype = None

K = 48
rng = np.random.default_rng(160002)
rows = rng.permutation(D)
degree = np.empty((len(rows),2), np.int32)
cols = np.empty((len(rows),K), np.int32)
t0 = time.monotonic()
for start in range(0,len(rows),32768):
    sl = slice(start,min(start+32768,len(rows)))
    x = np.ascontiguousarray(T[rows[sl]])
    lib.sample(len(x),x.ctypes.data,p.ctypes.data,q.ctypes.data,len(C),K,
               degree[sl].ctypes.data,cols[sl].ctypes.data,160002+start)
    assert cols[sl].min() >= 0 and cols[sl].max() < M
    # Verify every sampled edge against the original seed masks.
    for j in range(0,K,8):
        assert not np.any(U[cols[sl,j:j+8]] & x[:,None,:])
    if start==0 or (start//32768+1)%8==0:
        print("verified candidate rows",sl.stop,"seconds",round(time.monotonic()-t0,1),flush=True)

for i,label in enumerate(("common","paired")):
    thresholds = (0,1,3,7,15,31,63,127,255,511,1023)
    print(label,"degree min/max",int(degree[:,i].min()),int(degree[:,i].max()),
          "cumulative counts",[(x,int((degree[:,i]<=x).sum())) for x in thresholds],flush=True)

# Validate the exact counts as well as the sampled edges on independent rows.
for i in list(range(20))+[int(degree[:,j].argmin()) for j in (0,1)]:
    ok = ~np.any(U & T[rows[i]],axis=1)
    assert tuple(degree[i]) == (int(ok[:len(C)].sum()),int(ok[len(C):].sum()))
np.save(work/"seed-degrees.npy",degree[np.argsort(rows)])
ptr = np.arange(0,cols.size+1,K,dtype=np.int32)
g = csr_matrix((np.ones(cols.size,np.int8),cols.ravel(),ptr),shape=(len(rows),M))
match = maximum_bipartite_matching(g,perm_type="column")
assert len(match)==len(rows)
good = match>=0
assert len(np.unique(match[good]))==good.sum()
assert not np.any(U[match[good]] & T[rows[good]])
del g,cols
print("distinct extra slots matched",int(good.sum()),"of",len(rows),
      "unmatched",int((~good).sum()),"seconds",round(time.monotonic()-t0,1),flush=True)
owner = np.full(len(T),-1,np.int32)
for group in (C,L,R):
    owner[group]=seed_owner[group]
owner[rows[good]]=match[good]
U[match[good]] |= T[rows[good]]
sizes=np.bincount(owner[owner>=0],minlength=M)
left=rows[~good]
# A bin can hold more than one extra; use exact full-bin scans for a short tail.
if len(left)<=4096:
    for t in left:
        bins=ids(((U[:,0]&T[t,0])|(U[:,1]&T[t,1]))==0)
        if len(bins):
            b=bins[np.argmin(sizes[bins])]
            owner[t]=b
            sizes[b]+=1
            U[b]|=T[t]
np.save(work/"fan-owner2.npy",owner)
covered=ids(owner>=0)
s=covered[np.argsort(owner[covered],kind="stable")]
starts=sizes.cumsum()-sizes
checks=0
for j in range(1,int(sizes.max())):
    offsets=starts[sizes>j]
    for i in range(j):
        assert not np.any(T[s[offsets+i]] & T[s[offsets+j]])
        checks+=len(offsets)
assert np.all(pool[covered]) and np.all(sizes>0)
unplaced=ids(pool & (owner<0))
print("covered",len(covered),"bins",len(sizes),"unplaced",len(unplaced),
      "distinct pairs checked",checks,"size histogram",
      dict(zip(*[x.tolist() for x in np.unique(sizes,return_counts=True)])),flush=True)
print("owner2 SHA256",hashlib.sha256(owner.astype("<i4",copy=False).tobytes()).hexdigest())
if not len(unplaced):
    assert np.array_equal(owner>=0,pool)
    print("FAN ORBIT CERTIFIED")
else:
    print("unplaced sample",unplaced[:16].tolist(),
          "exact (common,paired) degrees",degree[np.argsort(rows)][np.searchsorted(D,unplaced[:16])].tolist())
```
