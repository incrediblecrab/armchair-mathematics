```python
import os, subprocess, time
from pathlib import Path
w = Path("hl12_work")
w.mkdir(exist_ok=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Row {
    U key;
    int lo=67, hi=-1;
    array<int64_t,67> a{};
};
int main(int argc,char**argv){
    int stop=atoi(argv[1]);
    vector<Row> old(1);
    old[0].key=0; old[0].lo=old[0].hi=0;old[0].a[0]=1;
    for(int m=2;m<=stop;m++){
        auto start=chrono::steady_clock::now();
        int d=m-1;
        vector<Row> v;
        unordered_map<U,int> ix;
        vector<U> inc(1<<d), ones(m);
        vector<int> pc(1<<d);
        for(int j=0;j<d;j++)ones[j+1]=ones[j]+(U(1)<<(5*j));
        for(int b=1;b<(1<<d);b++){
            inc[b]=inc[b&(b-1)]+(U(1)<<(5*__builtin_ctz(b)));
            pc[b]=__builtin_popcount(b);
        }
        unsigned long long edges=0;
        for(auto &row:old){
            int x[12],eq=0;
            for(int j=0;j<d;j++){
                x[j]=(row.key>>(5*j))&31;
                if(j && x[j-1]==x[j])eq|=1<<(j-1);
            }
            for(int b=0;b<(1<<d);b++){
                if(eq & ~b & (b>>1))continue;
                int q=pc[b],c=2*d-q,p=0;
                for(;p<d;p++){
                    int z=x[p]+((b>>p)&1)-p-1;
                    if(c>=z)break;
                }
                if(p<d && c==x[p]+((b>>p)&1)-p-1)continue;
                U z=row.key+inc[b],mask=(U(1)<<(5*p))-1;
                U k=((z&mask)-ones[p])+(U(c+p)<<(5*p))+((z&~mask)<<5);
                auto it=ix.try_emplace(k,v.size());
                if(it.second){v.emplace_back();v.back().key=k;}
                auto &out=v[it.first->second];
                out.lo=min(out.lo,row.lo+q);out.hi=max(out.hi,row.hi+q);
                int64_t* dst=&out.a[q];
                if(p&1)for(int j=row.lo;j<=row.hi;j++)dst[j]-=row.a[j];
                else for(int j=row.lo;j<=row.hi;j++)dst[j]+=row.a[j];
                edges++;
            }
        }
        long long neg=0; int64_t mx=0;
        for(auto &r:v){
            while(r.lo<=r.hi && !r.a[r.lo])r.lo++;
            while(r.hi>=r.lo && !r.a[r.hi])r.hi--;
            for(int k=r.lo;k<=r.hi;k++){neg+=r.a[k]<0;mx=max<int64_t>(mx,abs(r.a[k]));}
        }
        v.erase(remove_if(v.begin(),v.end(),[](auto&r){return r.lo>r.hi;}),v.end());
        old.swap(v);
        fprintf(stderr,"m=%d rows=%zu edges=%llu negative=%lld maxabs=%lld sec=%.2f\n",m,old.size(),edges,neg,(long long)mx,chrono::duration<double>(chrono::steady_clock::now()-start).count());
    }
    char fn[80];snprintf(fn,sizeof(fn),"schur%d.bin",stop);
    FILE*f=fopen(fn,"wb"); assert(f);
    for(auto&r:old){
        uint8_t lh[]={(uint8_t)r.lo,(uint8_t)r.hi};
        fwrite(&r.key,8,1,f); fwrite(lh,1,2,f);
        fwrite(&r.a[r.lo],8,r.hi-r.lo+1,f);
    }
    assert(!fclose(f));
}
'''
(w/"schur.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","-march=native","schur.cpp","-o","schur"],cwd=w,check=True)
p=subprocess.run(["./schur","11"],cwd=w,check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(p.stdout)
for f in ["/sys/fs/cgroup/memory.max","/sys/fs/cgroup/cpu.max"]:
    if os.path.exists(f): print(f,Path(f).read_text().strip())
print("local artifacts",[(f.name,f.stat().st_size) for f in w.iterdir()])
```
