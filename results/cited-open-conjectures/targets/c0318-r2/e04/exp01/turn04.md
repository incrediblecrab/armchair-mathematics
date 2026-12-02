```python
from pathlib import Path
from functools import cache
from collections import Counter
import ctypes as C
import hashlib, json, shutil, subprocess, tempfile, time
import numpy as np

start = time.monotonic()
root = Path(tempfile.mkdtemp(prefix="anchor-repair14-", dir=".")).resolve()
K, E = 58786, 16383
ch = [tuple(sorted((i, (i+d) % 14))) for d in range(2, 8)
      for i in range(7 if d == 7 else 14)]
bit = {e:1 << i for i,e in enumerate(ch)}
@cache
def tri(a,b):
    if b-a <= 2:
        return (0,)
    return tuple(x | y | bit.get((a,k),0) | bit.get((k,b),0)
                 for k in range(a+1,b) for x in tri(a,k) for y in tri(k,b))
T = sorted(tri(0,13))
tri.cache_clear()
N = len(T)
idx = {x:i for i,x in enumerate(T)}
assert len(idx) == N == 208012 and all(x.bit_count()==11 for x in T)
assert sum(bool(x&1) for x in T)==K
def bits(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x ^= a
maps = [[bit[tuple(sorted(((s*a+k)%14,(s*b+k)%14)))] for a,b in ch]
        for s in (1,-1) for k in range(14)]
seen = bytearray(N)
O = []
for i,x in enumerate(T):
    if not seen[i]:
        js = tuple(bits(x))
        o = sorted({idx[sum(m[j] for j in js)] for m in maps})
        assert o[0]==i and not any(seen[j] for j in o)
        for j in o: seen[j]=1
        O.append(np.array(o,np.int32))
assert all(seen) and len(O)==7528
rep = np.array([o[0] for o in O],np.int32)
W = np.frombuffer(b''.join(x.to_bytes(16,'little') for x in T),
                  dtype='<u8').reshape(N,2).copy()
R = W[rep]
cols = [int.from_bytes(np.packbits(((W[:,j//64]>>(j%64)) & 1).astype('u1'),
                                   bitorder='little').tobytes(),'little')
        for j in range(77)]
def qsize(x):
    s=0
    for j in bits(x): s |= cols[j]
    return s.bit_count()
q = np.array([qsize(T[r]) for r in rep],np.int32)
print("Initial exact Q range:",int(q.min()),int(q.max()),flush=True)

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <numeric>
#include <vector>
using namespace std;
struct W {uint64_t a,b;};
static bool dis(W x,W y){return !((x.a&y.a)|(x.b&y.b));}
static W add(W x,W y){return {x.a|y.a,x.b|y.b};}
struct RNG {
    uint32_t s;
    unsigned next(){s^=s<<13;s^=s>>17;s^=s<<5;return s;}
    int pick(int n){return next()%unsigned(n);}
};
struct Bin {W core{},u{};int m[7];int len=0,ncore=0,last=-1000000;};
extern "C" int pack(int n,int K,const W *w,const int32_t *ids,
                    unsigned ears,unsigned seed,uint16_t *out,int *d) {
    RNG r{seed};
    vector<Bin>B(K);
    vector<int> ord(n);
    iota(ord.begin(),ord.end(),0);
    for(int j=n-1;j>0;--j)swap(ord[j],ord[r.pick(j+1)]);
    auto item=[&](int k){return w[ids[k]];};
    auto priority=[&](int k){
        uint64_t a=item(k).a;
        return 8*__builtin_popcount(unsigned(a)&16383U)
              +__builtin_popcount(unsigned(a>>14)&16383U);
    };
    vector<int> bucket[120],g[15];
    for(int k:ord)bucket[priority(k)].push_back(k);
    for(int p=119;p>=0;--p)for(int k:bucket[p]){
        unsigned e=unsigned(item(k).a)&ears;
        g[e?__builtin_ctz(e):14].push_back(k);
    }
    fill(out,out+n,uint16_t(65535));
    fill(d,d+10,0);
    for(int e=0;e<14;++e){
        if(g[e].empty())continue;
        vector<int> free,used,var(K,-1);
        for(int b=0;b<K;++b)if(!(B[b].core.a&(1ULL<<e)))free.push_back(b);
        if(free.size()<g[e].size())return -101-e;
        for(int k:g[e]){
            W x=item(k);
            int pos=-1,via=-1;
            for(int j=0;j<64 && pos<0;++j){
                int z=r.pick(free.size());
                if(dis(x,B[free[z]].core))pos=z;
            }
            if(pos<0 && free.size()<=256){
                for(int z=0;z<(int)free.size();++z)
                    if(dis(x,B[free[z]].core)){pos=z;break;}
            }
            for(int j=0;j<40000 && pos<0 && !used.empty();++j){
                int b=used[r.pick(used.size())];
                if(!dis(x,B[b].core))continue;
                int z=r.pick(free.size());
                if(dis(item(var[b]),B[free[z]].core)){pos=z;via=b;}
            }
            if(pos<0){d[0]=ids[k];d[1]=free.size();return -1-e;}
            int b=free[pos];free[pos]=free.back();free.pop_back();used.push_back(b);
            if(via<0)var[b]=k;
            else {var[b]=var[via];var[via]=k;}
        }
        for(int b:used){
            int k=var[b];out[k]=b;++B[b].ncore;
            B[b].core=add(B[b].core,item(k));
        }
    }
    for(auto &b:B)b.u=b.core;
    auto put=[&](int k,int b){
        B[b].m[B[b].len++]=k;out[k]=b;B[b].u=add(B[b].u,item(k));
    };
    auto direct=[&](int k){
        W x=item(k);int best=-1,hits=0;
        for(int j=0;j<224 && hits<6;++j){
            int b=r.pick(K);
            if(dis(x,B[b].u)){
                ++hits;
                if(best<0 || B[b].len+B[b].ncore < B[best].len+B[best].ncore)best=b;
            }
        }
        if(best<0){
            int b=r.pick(K);
            for(int j=0;j<K;++j){
                if(dis(x,B[b].u)){best=b;break;}
                if(++b==K)b=0;
            }
        }
        if(best>=0)put(k,best);
        return best>=0;
    };
    vector<int> todo;
    for(int k:g[14]){
        if(!direct(k)){
            todo.push_back(k);
            if(todo.size()==1)d[0]=ids[k];
            if(todo.size()>256){d[1]=todo.size();return 10;}
        }
    }
    d[1]=todo.size();
    int budget=min(4000,160+30*int(todo.size()));
    vector<int> bumped(n,0);
    for(int step=0;!todo.empty() && step<budget;++step){
        int k=todo.back();todo.pop_back();W x=item(k);
        if(direct(k))continue;
        int best=-1,score=1000000000,eligible=0,b=r.pick(K);
        for(int j=0;j<K;++j){
            auto &v=B[b];
            if(dis(x,v.core)){
                ++eligible;
                int cost=0;
                for(int t=0;t<v.len;++t)if(!dis(x,item(v.m[t])))
                    cost+=10000+priority(v.m[t])+200*min(100,bumped[v.m[t]]);
                if(step-v.last<16)cost+=16000;
                if(cost<score){score=cost;best=b;}
            }
            if(++b==K)b=0;
        }
        d[2]=ids[k];d[3]=eligible;d[4]=step+1;
        if(best<0)return 11;
        auto &v=B[best];v.u=v.core;int kept=0;
        for(int t=0;t<v.len;++t){
            int y=v.m[t];
            if(dis(x,item(y))){v.m[kept++]=y;v.u=add(v.u,item(y));}
            else {out[y]=65535;todo.push_back(y);++bumped[y];}
        }
        v.len=kept;v.last=step;put(k,best);
    }
    d[5]=todo.size();if(!todo.empty())return 12;
    vector<W>check(K,W{0,0});
    for(int k=0;k<n;++k){
        int b=out[k];
        if(b>=K || !dis(check[b],item(k)))return 90;
        check[b]=add(check[b],item(k));
    }
    return 0;
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
assert cc
(root/"pack.cpp").write_text(cpp)
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(root/"pack.cpp"),
                "-o",str(root/"pack.so")],check=True)
f = C.CDLL(str(root/"pack.so")).pack
f.argtypes = [C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_uint,C.c_uint,
              C.c_void_p,C.c_void_p]
f.restype = C.c_int
def pack(ids,ears,seed):
    v=np.full(len(ids),65535,np.uint16)
    d=np.zeros(10,np.int32)
    code=f(len(ids),K,W.ctypes.data,ids.ctypes.data,ears,seed,
           v.ctypes.data,d.ctypes.data)
    if code>=90: raise AssertionError(("internal audit",code))
    return code,v,d[:6].tolist()
def audit(ids,v):
    assert len(v)==len(ids) and int(v.max())<K
    # In each bin, disjointness is equivalent to the OR containing 11 bits per member.
    un=np.zeros((K,2),dtype=np.uint64)
    for j in range(2): np.bitwise_or.at(un[:,j],v,W[ids,j])
    lut=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
    loads=np.bincount(v,minlength=K)
    assert np.array_equal(lut[un.view('u1')].sum(axis=1),11*loads)
    return int(np.count_nonzero(loads))
def sha(v): return hashlib.sha256(v.astype('<u2',copy=False).tobytes()).hexdigest()

U=np.ones(N,bool)
live=np.ones(len(O),bool)
attempted=set()
records=[]
roll=hashlib.sha256()
closed=False
with (root/"order.jsonl").open("w") as log:
    while live.any() and time.monotonic()-start<225:
        if len(records) in (64,272,512,1024,1536,2048) and not attempted:
            ids=np.flatnonzero(U).astype(np.int32)
            code,v,d=pack(ids,1|(1<<7),19)
            print("residual probe:",len(records),len(ids),"code",code,
                  "diagnostic",d,flush=True)
            if code==0:
                bins=audit(ids,v)
                np.save(root/"residual.npy",v,allow_pickle=False)
                print("AUDITED FULL RESIDUAL",len(ids),bins,sha(v),flush=True)
                closed=True
                break
        cand=np.flatnonzero(live)
        if attempted:
            cand=np.asarray([h for h in cand if h not in attempted],dtype=np.int32)
        if not len(cand):break
        h=int(cand[np.argmin(q[cand])]); i=int(rep[h]); a,b=R[h]
        ids=np.flatnonzero(U & (((W[:,0]&a)|(W[:,1]&b))!=0)).astype(np.int32)
        assert len(ids)==q[h] and U[O[h]].all()
        for seed in (1,17,93):
            code,v,d=pack(ids,T[i]&E,seed)
            if code==0:break
        if code:
            attempted.add(h)
            if len(attempted)<=4:
                print("stall: orbit,rep,Q,code,diagnostic",h,i,len(ids),code,d,
                      "first blocked chords",[ch[j] for j in bits(T[d[0]])],
                      flush=True)
            if len(attempted)>=4:break
            continue
        bins=audit(ids,v)
        name=f"bins-{h}.npy"
        np.save(root/name,v,allow_pickle=False)
        row=[h,i,len(O[h]),len(ids),bins,seed,d[1],d[4],name,sha(v)]
        text=json.dumps(row,separators=(',',':'))+"\n"
        log.write(text);log.flush();roll.update(text.encode())
        records.append(row);attempted.clear()
        if len(records)<=2 or len(records)%50==0:
            print("verified",len(records),row[:8],"elapsed",
                  round(time.monotonic()-start,1),flush=True)
        for j in O[h]:
            q-=(((R[:,0]&W[j,0])|(R[:,1]&W[j,1]))!=0)
        U[O[h]]=False;live[h]=False
print("Verified removals:",len(records),"triangulations:",int((~U).sum()),
      "residual:",int(U.sum()),"fully certified:",closed or not live.any())
print("Removed orbit counts by ear count:",
      sorted(Counter((T[r[1]]&E).bit_count() for r in records).items()))
if records: print("first and last certificate:",records[0],records[-1])
print("order SHA256:",roll.hexdigest(),"directory:",root,
      "elapsed:",round(time.monotonic()-start,1))
```
