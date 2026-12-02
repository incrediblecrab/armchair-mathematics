```python
from pathlib import Path
from functools import cache
from collections import Counter
import ctypes as C
import hashlib, json, shutil, subprocess, tempfile, time
import numpy as np

start = time.monotonic()
root = Path(tempfile.mkdtemp(prefix="anchor14-", dir=".")).resolve()
print("certificate directory:", root, flush=True)

n, K = 14, 58786
ch = [tuple(sorted((i, (i+d) % n))) for d in range(2, 8)
      for i in range(7 if d == 7 else 14)]
bit = {e: 1 << j for j, e in enumerate(ch)}
@cache
def tri(a, b):
    if b-a <= 2:
        return (0,)
    return tuple(x | y | bit.get((a,k), 0) | bit.get((k,b), 0)
                 for k in range(a+1,b) for x in tri(a,k) for y in tri(k,b))
T = sorted(tri(0,13))
tri.cache_clear()
N = len(T)
idx = {x:i for i,x in enumerate(T)}
assert len(idx) == N == 208012 and all(x.bit_count() == 11 for x in T)
assert sum(bool(x & 1) for x in T) == K

def bits(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x ^= a

maps = [[bit[tuple(sorted(((s*a+k)%14,(s*b+k)%14)))] for a,b in ch]
        for s in (1,-1) for k in range(14)]
seen = bytearray(N)
orbits = []
for i,x in enumerate(T):
    if seen[i]:
        continue
    js = list(bits(x))
    o = sorted({idx[sum(m[j] for j in js)] for m in maps})
    assert o[0] == i and not any(seen[j] for j in o)
    for j in o:
        seen[j] = 1
    orbits.append(o)
assert all(seen) and len(orbits) == 7528

W = np.frombuffer(b''.join(x.to_bytes(16,'little') for x in T),
                  dtype='<u8').reshape(N,2).copy()
def incidence(j):
    col = ((W[:,j//64] >> (j%64)) & 1).astype(np.uint8)
    return int.from_bytes(np.packbits(col,bitorder="little").tobytes(),"little")
cols = list(map(incidence,range(77)))
def poolsize(x):
    u = 0
    for j in bits(x):
        u |= cols[j]
    return u.bit_count()
E = (1<<14)-1
initial_q = [poolsize(T[o[0]]) for o in orbits]
two = sorted((h for h,o in enumerate(orbits) if (T[o[0]]&E).bit_count()==2),
             key=lambda h:(initial_q[h],orbits[h][0]))
print("enumeration:", N, "orbits:", len(orbits), "minimum initial Q:", min(initial_q),
      "two-ear orbits:", len(two), "two-ear Q histogram:",
      sorted(Counter(initial_q[h] for h in two).items()), flush=True)

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <numeric>
#include <vector>
using namespace std;
struct W { uint64_t a,b; };
static bool dis(W x,W y){return !((x.a&y.a)|(x.b&y.b));}
static W add(W x,W y){return {x.a|y.a,x.b|y.b};}
struct Rand {
    uint32_t s;
    unsigned next(){s^=s<<13;s^=s>>17;s^=s<<5;return s;}
    int pick(int n){return next()%unsigned(n);}
};
extern "C" int pack(int n,int K,const W *w,const int32_t *ids,
                    unsigned ears,unsigned seed,uint16_t *out) {
    Rand r{seed};
    vector<W> base(K,W{0,0});
    vector<uint8_t> load(K,0);
    vector<vector<int>> group(15);
    vector<int> ord(n);
    iota(ord.begin(),ord.end(),0);
    for(int j=n-1;j>0;--j)swap(ord[j],ord[r.pick(j+1)]);
    vector<int> bucket[120];
    for(int k:ord){
        unsigned a=unsigned(w[ids[k]].a);
        int p=8*__builtin_popcount(a&16383U)+__builtin_popcount((a>>14)&16383U);
        bucket[p].push_back(k);
    }
    for(int p=119;p>=0;--p)for(int k:bucket[p]){
        unsigned e=unsigned(w[ids[k]].a)&ears;
        group[e?__builtin_ctz(e):14].push_back(k);
    }
    for(int e=0;e<14;++e){
        auto &g=group[e];
        if(g.empty())continue;
        vector<int> free,used,var(K,-1);
        for(int b=0;b<K;++b)if(!(base[b].a&(1ULL<<e)))free.push_back(b);
        if(free.size()<g.size())return -101-e;
        for(int k:g){
            W x=w[ids[k]];
            int pos=-1,via=-1;
            for(int j=0;j<64 && pos<0;++j){
                int z=r.pick(free.size());
                if(dis(x,base[free[z]]))pos=z;
            }
            if(pos<0 && free.size()<=256){
                for(int z=0;z<(int)free.size();++z)
                    if(dis(x,base[free[z]])){pos=z;break;}
            }
            for(int j=0;j<40000 && pos<0 && !used.empty();++j){
                int m=used[r.pick(used.size())];
                if(!dis(x,base[m]))continue;
                int z=r.pick(free.size());
                if(dis(w[ids[var[m]]],base[free[z]])){pos=z;via=m;}
            }
            if(pos<0)return -1-e;
            int dest=free[pos];free[pos]=free.back();free.pop_back();
            used.push_back(dest);
            if(via<0)var[dest]=k;
            else {var[dest]=var[via];var[via]=k;}
        }
        for(int b:used){
            int k=var[b];out[k]=b;++load[b];base[b]=add(base[b],w[ids[k]]);
        }
    }
    for(int k:group[14]){
        W x=w[ids[k]];
        int best=-1,hits=0;
        for(int j=0;j<192 && hits<5;++j){
            int b=r.pick(K);
            if(dis(x,base[b])){
                ++hits;
                if(best<0 || load[b]<load[best])best=b;
            }
        }
        if(best<0){
            int b=r.pick(K);
            for(int j=0;j<K;++j){
                if(dis(x,base[b])){best=b;break;}
                if(++b==K)b=0;
            }
        }
        if(best<0)return 1+k;
        out[k]=best;++load[best];base[best]=add(base[best],x);
    }
    return 0;
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "compiler unavailable"
(root/"pack.cpp").write_text(cpp)
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(root/"pack.cpp"),
                "-o",str(root/"pack.so")],check=True)
f = C.CDLL(str(root/"pack.so")).pack
f.argtypes = [C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_uint,C.c_uint,C.c_void_p]
f.restype = C.c_int

U = np.ones(N,dtype=bool)
def pool(rep):
    a,b = W[rep]
    return np.flatnonzero(U & (((W[:,0]&a)|(W[:,1]&b)) != 0)).astype(np.int32)
def attempt(ids, ears, seed):
    v = np.empty(len(ids),np.uint16)
    code = f(len(ids),K,W.ctypes.data,ids.ctypes.data,ears,seed,v.ctypes.data)
    return code,v
def audit(ids, v):
    assert len(v)==len(ids) and int(v.max()) < K
    used = [0]*K
    for i,b in zip(ids.tolist(),v.tolist()):
        x=T[i]
        assert not (x & used[b])
        used[b] |= x
    return sum(bool(x) for x in used)
def digest(v):
    return hashlib.sha256(v.astype('<u2',copy=False).tobytes()).hexdigest()

removed = []
failed = []
with (root/"order.jsonl").open("w") as log:
    for h in two:
        if time.monotonic()-start > 240:
            break
        o = orbits[h]
        i = o[0]
        ids = pool(i)
        assert U[o].all() and i in ids
        for seed in (1,2,3):
            code,v = attempt(ids,T[i]&E,seed)
            if code == 0:
                break
        if code:
            failed.append((h,i,len(ids),code))
            if len(failed)<=4:
                print("stalled:",failed[-1],flush=True)
            if len(failed)>=4 and not removed:
                break
            continue
        b = audit(ids,v)
        name = f"orbit-{h}.npy"
        np.save(root/name,v,allow_pickle=False)
        row = dict(orbit=h,rep=i,orbit_size=len(o),pool=len(ids),bins=b,seed=seed,
                   assignment=name,sha256=digest(v))
        log.write(json.dumps(row,separators=(',',':'))+"\n")
        log.flush()
        removed.append(row)
        U[o]=False
        if len(removed)<=2 or len(removed)%50==0:
            print("verified:",len(removed),"latest:",(h,i,len(ids),b),
                  "elapsed:",round(time.monotonic()-start,1),flush=True)

print("certified orbits:",len(removed),"certified triangulations:",int((~U).sum()),
      "residual:",int(U.sum()),"failed attempts:",len(failed),flush=True)
if removed:
    print("first:",removed[0],"last:",removed[-1])
    live2 = {r["orbit"] for r in removed}
    livebits = int.from_bytes(np.packbits(U,bitorder="little").tobytes(),"little")
    cols = [c & livebits for c in cols]
    q,h = min((poolsize(T[o[0]]),h) for h,o in enumerate(orbits) if h not in live2)
    print("minimum remaining Q:",q,"orbit:",h,"rep:",orbits[h][0],
          "ears:",(T[orbits[h][0]]&E).bit_count())
    ids = np.flatnonzero(U).astype(np.int32)
    if time.monotonic()-start < 265:
        code,v = attempt(ids,0,1)
        if code == 0:
            b = audit(ids,v)
            np.save(root/"residual.npy",v,allow_pickle=False)
            print("FULL RESIDUAL CERTIFICATE:",len(ids),"triangulations in",b,
                  "bins; assignment SHA256:",digest(v))
        else:
            print("residual greedy packing stalled; return code:",code,
                  "(not an intersecting-family witness)")
print("elapsed:",round(time.monotonic()-start,1),flush=True)
```
