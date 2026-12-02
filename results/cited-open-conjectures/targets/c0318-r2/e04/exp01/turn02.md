```python
from pathlib import Path
import sys, shutil, subprocess, time, json, hashlib, ctypes as C
import numpy as np

root, = [p.parent for p in Path(".").glob("kalai14-*/experiment.py")]
sys.path.insert(0, str(root.resolve()))
import experiment as ex

cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <random>
#include <vector>
using namespace std;
struct W { uint64_t a,b; };
static bool dis(W x,W y){return !((x.a&y.a)|(x.b&y.b));}
static W join(W x,W y){return {x.a|y.a,x.b|y.b};}

extern "C" int pack(int n, int K, const W *w, const int *ids,
                    uint32_t ears, unsigned seed, uint16_t *out) {
    mt19937 gen(seed);
    auto pick=[&](int n){return int(gen()%unsigned(n));};
    vector<W> base(K,W{0,0});
    vector<int> load(K,0);
    vector<vector<int>> group(15);
    for(int k=0;k<n;++k){
        unsigned e=unsigned(w[ids[k]].a)&ears;
        group[e?__builtin_ctz(e):14].push_back(k);
    }
    for(int e=0;e<=14;++e){
        auto &g=group[e];
        shuffle(g.begin(),g.end(),gen);
        auto priority=[&](int k){
            uint64_t a=w[ids[k]].a;
            return 8*__builtin_popcount(unsigned(a)&16383U)
                   +__builtin_popcount(unsigned(a>>14)&16383U);
        };
        stable_sort(g.begin(),g.end(),[&](int i,int j){return priority(i)>priority(j);});
        if(e==14) break;
        if(g.empty()) continue;
        vector<int> free, used, var(K,-1);
        for(int b=0;b<K;++b) if(!(base[b].a&(1ULL<<e))) free.push_back(b);
        if(free.size()<g.size()) return -100-e;
        for(int k:g){
            W x=w[ids[k]];
            int pos=-1,via=-1;
            for(int j=0;j<64 && pos<0;++j){
                int z=pick(free.size());
                if(dis(x,base[free[z]])) pos=z;
            }
            if(pos<0 && free.size()<=256){
                for(int z=0;z<(int)free.size();++z)
                    if(dis(x,base[free[z]])){pos=z;break;}
            }
            for(int j=0;j<40000 && pos<0 && !used.empty();++j){
                int m=used[pick(used.size())];
                if(!dis(x,base[m])) continue;
                int z=pick(free.size());
                if(dis(w[ids[var[m]]],base[free[z]])){pos=z;via=m;}
            }
            if(pos<0) return -1-e;
            int dest=free[pos];
            free[pos]=free.back(); free.pop_back(); used.push_back(dest);
            if(via<0) var[dest]=k;
            else {var[dest]=var[via];var[via]=k;}
        }
        for(int b:used){
            int k=var[b];out[k]=b;++load[b];
            base[b]=join(base[b],w[ids[k]]);
        }
    }
    for(int k:group[14]){
        W x=w[ids[k]];
        int best=-1,hits=0;
        for(int j=0;j<256 && hits<8;++j){
            int b=pick(K);
            if(dis(x,base[b])){
                ++hits;
                if(best<0 || load[b]<load[best]) best=b;
            }
        }
        if(best<0){
            int b=pick(K);
            for(int j=0;j<K;++j){
                if(dis(x,base[b])){best=b;break;}
                if(++b==K)b=0;
            }
        }
        if(best<0)return 1+k;
        out[k]=best;++load[best];base[best]=join(base[best],x);
    }
    return 0;
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler; use a NumPy implementation next turn."
(root/"dedicated.cpp").write_text(cpp)
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(root/"dedicated.cpp"),
                "-o",str(root/"dedicated.so")],check=True)
driver = r'''
from pathlib import Path
import ctypes as C, time, json
import numpy as np
import experiment as ex
root=ex.ROOT
K=ex.K
def words(T):
    return np.frombuffer(b''.join(x.to_bytes(16,'little') for x in T),
                         dtype='<u8').reshape(-1,2).copy()
def since(R, V):
    return np.count_nonzero((R[:,None,0]&V[:,0]) | (R[:,None,1]&V[:,1]),axis=1)
def go(seconds=185, limit=400):
    T,rid,period,rr,dih=ex.enumerate14()
    a=np.load(root/'initial-bins.npy')
    W=words(T)
    U=np.ones(len(T),dtype=bool)
    unions=words(ex.audit(T,a))
    stats=np.load(root/'initial-stats.npy')
    reps=stats[:,0]
    assert list(reps)==[o[0] for o in dih]
    R=W[reps]
    bcnt=stats[:,2].copy()
    qcnt=stats[:,3].copy()
    live=np.ones(len(reps),dtype=bool)
    f=C.CDLL(str(root/'dedicated.so')).pack
    f.argtypes=[C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_uint32,C.c_uint,C.c_void_p]
    f.restype=C.c_int
    record=root/'order.jsonl'
    def drop(h):
        assert live[h]
        ids=np.asarray(dih[h],dtype=np.int32)
        assert np.all(U[ids])
        bins=np.unique(a[ids])
        before=unions[bins].copy()
        np.bitwise_xor.at(unions[:,0],a[ids],W[ids,0])
        np.bitwise_xor.at(unions[:,1],a[ids],W[ids,1])
        bcnt[:]-=(since(R,before)-since(R,unions[bins])).astype(np.int32)
        qcnt[:]-=since(R,W[ids]).astype(np.int32)
        U[ids]=False
        live[h]=False
    def pool(h):
        x,y=R[h]
        return np.flatnonzero(U & (((W[:,0]&x)|(W[:,1]&y))!=0)).astype(np.int32)
    def audit(h,ids,b):
        assert len(b)==len(ids)==qcnt[h] and int(b.max())<K
        accum=[0]*K
        for i,j in zip(ids.tolist(),b.tolist()):
            x=T[i]
            assert not (accum[j]&x)
            accum[j]|=x
        return sum(bool(x) for x in accum)
    def save(row):
        with record.open('a') as out:
            out.write(json.dumps(row,separators=(',',':'))+'\n')
    old=0
    if record.exists():
        for line in record.read_text().splitlines():
            row=json.loads(line); h=row['orbit']
            if row['method']=='global': assert bcnt[h]==row['bins']<=K
            else:
                ids=pool(h)
                b=np.load(root/row['file'],allow_pickle=False)
                assert audit(h,ids,b)==row['bins']
            drop(h);old+=1
    start=time.monotonic()
    count=0; failed=set()
    while live.any() and count<limit and time.monotonic()-start<seconds:
        if np.count_nonzero(unions.any(axis=1))<=K:
            print("RESIDUAL FULLY CERTIFIED",U.sum(),np.count_nonzero(unions.any(axis=1)))
            break
        hit=np.flatnonzero(live & (bcnt<=K))
        if len(hit):
            h=int(hit[0]); size=int(bcnt[h])
            save(dict(orbit=h,rep=int(reps[h]),method='global',bins=size))
        else:
            cand=np.flatnonzero(live)
            if failed: cand=np.array([i for i in cand if i not in failed],dtype=np.int32)
            if not len(cand):break
            h=int(cand[np.argmin(qcnt[cand])])
            ids=pool(h)
            assert len(ids)==qcnt[h]
            ears=T[reps[h]]&ex.E
            b=np.empty(len(ids),np.uint16)
            for seed in range(3):
                code=f(len(ids),K,W.ctypes.data,ids.ctypes.data,ears,seed,b.ctypes.data)
                if code==0:break
            if code:
                failed.add(h)
                if len(failed)<=4:
                    print("dedicated stalled",int(reps[h]),len(ids),"error",code,flush=True)
                if len(failed)>=4:break
                continue
            size=audit(h,ids,b)
            file='bins-%05d.npy'%h
            np.save(root/file,b,allow_pickle=False)
            save(dict(orbit=h,rep=int(reps[h]),method='dedicated',pool=len(ids),
                      bins=size,seed=seed,file=file))
        if count<2 or (count+1)%50==0:
            print("removal",old+count+1,"representative",int(reps[h]),"orbit",len(dih[h]),
                  "Q",int(qcnt[h]),"bins",size,"elapsed",round(time.monotonic()-start,1),
                  flush=True)
        drop(h); count+=1
        failed.clear()
    print("verified removals",old+count,"remaining triangulations",int(U.sum()),
          "remaining orbits",int(live.sum()),"initial packing, surviving bins",
          int(np.count_nonzero(unions.any(axis=1))),flush=True)
    if live.any():
        i=int(np.flatnonzero(live)[np.argmin(qcnt[live])])
        print("minimum remaining Q",int(qcnt[i]),"rep",int(reps[i]),
              "ears",(T[reps[i]]&ex.E).bit_count(),"minimum global bin hits",int(bcnt[live].min()))
    print("certificate directory",root)
if __name__=='__main__':go()
'''
p=root/"driver.py"
p.write_text(driver)
exec(compile(driver,str(p),"exec"),{"__name__":"__main__","__file__":str(p)})
```
