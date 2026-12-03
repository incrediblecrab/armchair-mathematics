```python
import ctypes as ct
import hashlib
import shutil
import subprocess
import tempfile
import time
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

t0 = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="kalai-fan3-", dir=".")).resolve()
ch = [(i,j) for i in range(16) for j in range(i+2,16) if (i,j)!=(0,15)]
bit = {e:k for k,e in enumerate(ch)}
def mask(es):
    v = [0,0]
    for e in es:
        k = bit[e]
        v[k//64] |= 1 << (k%64)
    return np.array(v,np.uint64)

@lru_cache(None)
def triang(i,j):
    if j-i<=2:
        return np.zeros((1,2),np.uint64)
    out = []
    for k in range(i+1,j):
        m = mask(e for e in ((i,k),(k,j)) if e in bit)
        out.append((triang(i,k)[:,None,:] | triang(k,j)[None,:,:] | m).reshape(-1,2))
    return np.concatenate(out)

T = triang(0,15)
triang.cache_clear()
def has(e):
    k = bit[e]
    return (T[:,k//64] & np.uint64(1<<(k%64))) != 0
def ids(x):
    return np.flatnonzero(x).astype(np.int32)
def keys(x):
    return np.ascontiguousarray(x).view("V16").ravel()

A,B = has((0,2)),has((0,14))
fan = mask((0,j) for j in range(2,15))
pool = np.any(T & fan,axis=1)
assert np.array_equal(pool,~has((1,15)))
C,L,R,D = map(ids,(A&B,A&~B,B&~A,pool&~A&~B))
M = len(C)+len(L)
assert (len(T),M,len(C),len(L),len(R),len(D)) == (2674440,742900,208012,534888,534888,653752)
f = {0:2, **{j:j+1 for j in range(2,14)}, 14:0,15:1}
left = T[L]
image = np.broadcast_to(mask([(0,14)]),left.shape).copy()
for k,(i,j) in enumerate(ch):
    if 1 in (i,j) or (i,j)==(0,2):
        continue
    h = bit[tuple(sorted((f[i],f[j])))]
    image[:,h//64] |= ((left[:,k//64] >> np.uint64(k%64)) & np.uint64(1)) << np.uint64(h%64)
rk = keys(T[R])
o = np.argsort(rk)
pos = np.searchsorted(rk[o],keys(image))
assert np.all(pos<len(R))
partners = R[o[pos]]
assert np.array_equal(T[partners],image) and len(np.unique(partners))==len(R)
assert not np.any(left & image)
U = np.concatenate((T[C],left|image))
print("Regenerated pool and verified all 534888 matching edges.",flush=True)

src = r"""
#include <cstdint>
#include <vector>
#include <algorithm>
using u64=uint64_t;
struct Msk {u64 a,b;};
static u64 rnd(u64 &s){
    u64 z=(s+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
struct DP {
    int n,cat[16]{},off[16][16]{},w[16][16]{};
    const Msk *p; bool ex;
    DP(int n_,const Msk*p_,bool ex_):n(n_),p(p_),ex(ex_){
        cat[1]=1;
        for(int d=2;d<n;d++) for(int s=1;s<d;s++){
            off[d][s]=cat[d];cat[d]+=cat[s]*cat[d-s];
        }
    }
    int count(Msk x){
        for(int i=0;i<n-1;i++)w[i][i+1]=1;
        for(int d=2;d<n;d++)for(int i=0;i+d<n;i++){
            int j=i+d,t=0; Msk v=p[16*i+j];
            if(!(ex && i==0 && j==n-2) && !((v.a&x.a)|(v.b&x.b)))
                for(int k=i+1;k<j;k++)t+=w[i][k]*w[k][j];
            w[i][j]=t;
        }
        return w[0][n-1];
    }
    int lift(int i,int j,int r)const{
        if(j-i<=2)return 0;
        for(int k=i+1;k<j;k++){
            int b=w[k][j],v=w[i][k]*b;
            if(r>=v){r-=v;continue;}
            return off[j-i][k-i]+lift(i,k,r/b)*cat[j-k]+lift(k,j,r%b);
        }
        return -10000000;
    }
};
extern "C" void sample(int N,const Msk*x,const Msk*p,const Msk*q,int C,int K,
                       int*deg,int*cols,u64 seed){
    DP c(14,p,false),e(15,q,true);
    for(int i=0;i<N;i++){
        int nc=c.count(x[i]),ne=e.count(x[i]);
        deg[2*i]=nc; deg[2*i+1]=ne;
        int ke=ne ? (nc ? 3*K/4:K):0;
        for(int j=0;j<K;j++){
            bool pair=j<ke;
            int a=pair?j:j-ke,b=pair?ke:K-ke,num=pair?ne:nc;
            if(!num){cols[i*K+j]=-1;continue;}
            int lo=(int)((int64_t)a*num/b),hi=(int)((int64_t)(a+1)*num/b);
            int r=lo+(hi>lo?rnd(seed)%(hi-lo):0);
            cols[i*K+j]=pair?C+e.lift(0,14,r):c.lift(0,13,r);
        }
    }
}
static bool overlap(Msk x,Msk y){return (x.a&y.a)|(x.b&y.b);}
template<class F> void bits(Msk v,F f){
    for(u64 x=v.a;x;x&=x-1)f(__builtin_ctzll(x));
    for(u64 x=v.b;x;x&=x-1)f(64+__builtin_ctzll(x));
}
extern "C" void repair(int N,int M,const Msk*x,const Msk*seeds,int *own,
                       int H,const int*hard,int *stats,u64 seed){
    int W=(M+63)/64;
    std::vector<u64> base(104*W),live;
    std::vector<std::vector<int>> extra(M);
    auto toggle=[&](std::vector<u64>&idx,int b,Msk v){
        bits(v,[&](int k){idx[k*W+(b>>6)]^=1ULL<<(b&63);});
    };
    for(int b=0;b<M;b++)toggle(base,b,seeds[b]);
    live=base;
    for(int i=0;i<N;i++)if(own[i]>=0){
        extra[own[i]].push_back(i);toggle(live,own[i],x[i]);
    }
    auto visit=[&](const std::vector<u64>&idx,int i,int omit,auto callback){
        const u64* p[16];int n=0;
        bits(x[i],[&](int k){p[n++]=idx.data()+k*W;});
        int w=rnd(seed)%W;
        for(int s=0;s<W;s++,w=(w+1==W?0:w+1)){
            u64 bad=0;for(int a=0;a<n;a++)bad|=p[a][w];
            u64 ok=~bad;
            if(w==W-1 && (M&63))ok&=(1ULL<<(M&63))-1;
            if(omit>=0 && w==(omit>>6))ok&=~(1ULL<<(omit&63));
            while(ok){
                int b=64*w+__builtin_ctzll(ok);ok&=ok-1;
                if(callback(b))return true;
            }
        }
        return false;
    };
    auto add=[&](int i,int b){
        own[i]=b;extra[b].push_back(i);toggle(live,b,x[i]);
    };
    for(int h=0;h<H;h++){
        int i=hard[h];
        if(visit(live,i,-1,[&](int b){add(i,b);return true;})){stats[0]++;continue;}
        int tries=0;
        visit(base,i,-1,[&](int b){
            int victim=-1;
            for(int j:extra[b])if(overlap(x[i],x[j])){
                if(victim>=0)return false;victim=j;
            }
            if(victim<0)return false;
            int dest=-1;
            visit(live,victim,b,[&](int d){dest=d;return true;});
            if(dest<0)return ++tries==128;
            auto &v=extra[b];v.erase(std::find(v.begin(),v.end(),victim));
            toggle(live,b,x[victim]);add(victim,dest);add(i,b);stats[1]++;
            return true;
        });
    }
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
(work/"solve.cc").write_text(src)
subprocess.run([cc,"-O3","-std=c++17","-fPIC","-shared",str(work/"solve.cc"),"-o",str(work/"solve.so")],check=True)
lib = ct.CDLL(str(work/"solve.so"))
I,P,S = ct.c_int,ct.c_void_p,ct.c_uint64
lib.sample.argtypes = [I,P,P,P,I,I,P,P,S]
lib.repair.argtypes = [I,I,P,P,P,I,P,P,S]
lib.sample.restype = lib.repair.restype = None

def forbidden(v,paired):
    out = np.zeros((16,16,2),np.uint64)
    for i,a in enumerate(v):
        for j in range(i+2,len(v)):
            if (i,j)==(0,len(v)-1):
                continue
            b = v[j]
            es = [(a,b)]
            if paired:
                es.append(tuple(sorted((f[a],f[b]))))
            out[i,j] = mask(es)
    return out

p = forbidden([0,*range(2,15)],False)
q = forbidden([0,*range(2,16)],True)
rows = np.random.default_rng(160003).permutation(D)
x = np.ascontiguousarray(T[rows])
K = 48
deg = np.empty((len(x),2),np.int32)
cols = np.empty((len(x),K),np.int32)
for a in range(0,len(x),32768):
    sl = slice(a,min(a+32768,len(x)))
    lib.sample(len(x[sl]),x[sl].ctypes.data,p.ctypes.data,q.ctypes.data,len(C),K,
               deg[sl].ctypes.data,cols[sl].ctypes.data,160003+a)
    assert np.all((cols[sl]>=0)&(cols[sl]<M))
    for j in range(0,K,8):
        assert not np.any(U[cols[sl,j:j+8]] & x[sl,None,:])
    if a==0 or (a//32768+1)%5==0:
        print("rows with verified candidate edges",sl.stop,"seconds",round(time.monotonic()-t0,1),flush=True)

for j,label in enumerate(("common","paired")):
    print(label,"exact degree range",deg[:,j].min(),deg[:,j].max(),"cumulative",
          [(h,int((deg[:,j]<=h).sum())) for h in (0,1,3,7,15,31,63,255,1023)],flush=True)
for i in [*range(12),int(deg[:,0].argmin()),int(deg[:,1].argmin())]:
    ok = ~np.any(U & x[i],axis=1)
    assert tuple(deg[i])==(int(ok[:len(C)].sum()),int(ok[len(C):].sum()))
ptr = np.arange(0,cols.size+1,K,dtype=np.int32)
g = csr_matrix((np.ones(cols.size,np.int8),cols.ravel(),ptr),shape=(len(x),M))
m = np.ascontiguousarray(maximum_bipartite_matching(g,perm_type="column"),dtype=np.int32)
del g,cols
good = m>=0
assert len(m)==len(x) and len(np.unique(m[good]))==good.sum() and not np.any(x[good]&U[m[good]])
print("distinct extra slots matched",good.sum(),"unmatched",(~good).sum(),flush=True)
for sweep in range(3):
    h = ids(m<0)
    if not len(h):
        break
    h = np.ascontiguousarray(h[np.argsort(deg[h].sum(axis=1),kind="stable")])
    stats = np.zeros(2,np.int32)
    lib.repair(len(x),M,x.ctypes.data,U.ctypes.data,m.ctypes.data,len(h),h.ctypes.data,stats.ctypes.data,160103+sweep)
    print("repair direct / relocated",stats.tolist(),"remaining",int((m<0).sum()),flush=True)
    if not stats.sum():
        break

owner = np.full(len(T),-1,np.int32)
owner[C] = np.arange(len(C),dtype=np.int32)
owner[L] = owner[partners] = np.arange(len(C),M,dtype=np.int32)
owner[rows] = m
covered = ids(owner>=0)
order = covered[np.argsort(owner[covered],kind="stable")]
sizes = np.bincount(owner[order],minlength=M)
starts = sizes.cumsum()-sizes
checks = 0
for j in range(1,int(sizes.max())):
    offsets = starts[sizes>j]
    for i in range(j):
        assert not np.any(T[order[offsets+i]] & T[order[offsets+j]])
        checks += len(offsets)
assert np.all(sizes>0) and np.all(pool[covered])
print("covered / pool",len(covered),int(pool.sum()),"bins",M,"size histogram",
      dict(zip(*[u.tolist() for u in np.unique(sizes,return_counts=True)])),
      "pairs checked",checks,"owner SHA256",hashlib.sha256(owner.astype("<i4",copy=False).tobytes()).hexdigest(),flush=True)
if np.all(m>=0):
    assert np.array_equal(owner>=0,pool)
    print("FAN ORBIT CERTIFIED; 16 distinct fans, 32752 other two-ear triangulations.")
else:
    h = ids(m<0)
    print("unplaced sample (triangulation ID, low word, high word, common degree, paired degree)",
          [(int(rows[i]),*map(int,x[i]),*map(int,deg[i])) for i in h[:10]])
```
