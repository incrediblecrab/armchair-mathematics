```python
from pathlib import Path
import os, shutil, subprocess
w = Path("hl12_work")
s = (w/"schur.cpp").read_text()
s = s[:s.index("int main(")] + r'''
static unsigned shard(U k,int count){
    k^=k>>30;k*=0xbf58476d1ce4e5b9ULL;k^=k>>27;k*=0x94d049bb133111ebULL;
    return (k^(k>>31))&(count-1);
}
int main(int argc,char**argv){
    int groups=atoi(argv[1]), first=atoi(argv[2]), last=atoi(argv[3]);
    vector<Row> old;old.reserve(716542);
    FILE*f=fopen("schur11.bin","rb");assert(f);
    U key;
    while(fread(&key,8,1,f)){
        old.emplace_back();auto &r=old.back();r.key=key;
        uint8_t lh[2];assert(fread(lh,1,2,f)==2);r.lo=lh[0];r.hi=lh[1];
        assert(fread(&r.a[r.lo],8,r.hi-r.lo+1,f)==size_t(r.hi-r.lo+1));
    }
    fclose(f);
    const int d=11;
    vector<U> inc(1<<d),ones(12);
    vector<int> pc(1<<d);
    vector<vector<int>> masks(1<<(d-1));
    for(int j=0;j<d;j++)ones[j+1]=ones[j]+(U(1)<<(5*j));
    for(int b=1;b<(1<<d);b++){
        inc[b]=inc[b&(b-1)]+(U(1)<<(5*__builtin_ctz(b)));
        pc[b]=__builtin_popcount(b);
    }
    for(int e=0;e<1<<(d-1);e++)
        for(int b=0;b<1<<d;b++)if(!(e & ~b & (b>>1)))masks[e].push_back(b);
    for(int g=first;g<last;g++){
        auto start=chrono::steady_clock::now();
        vector<Row> v; v.reserve(4000000/groups+1000);
        unordered_map<U,int> ix;ix.reserve(4000000/groups+1000);
        unsigned long long edges=0;
        for(auto &row:old){
            int x[12],eq=0;
            for(int j=0;j<d;j++){
                x[j]=(row.key>>(5*j))&31;
                if(j && x[j-1]==x[j])eq|=1<<(j-1);
            }
            for(int b:masks[eq]){
                int q=pc[b],c=2*d-q,p=0;
                for(;p<d;p++){
                    int z=x[p]+((b>>p)&1)-p-1;
                    if(c>=z)break;
                }
                if(p<d && c==x[p]+((b>>p)&1)-p-1)continue;
                U z=row.key+inc[b],mask=(U(1)<<(5*p))-1;
                U k=((z&mask)-ones[p])+(U(c+p)<<(5*p))+((z&~mask)<<5);
                if(shard(k,groups)!=unsigned(g))continue;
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
        char fn[80];snprintf(fn,sizeof(fn),"s12-%d-%d.bin",groups,g);
        f=fopen(fn,"wb");assert(f);
        long long neg=0,nr=0;int64_t mx=0;
        for(auto&r:v){
            while(r.lo<=r.hi && !r.a[r.lo])r.lo++;
            while(r.hi>=r.lo && !r.a[r.hi])r.hi--;
            if(r.lo>r.hi)continue;
            nr++;
            for(int k=r.lo;k<=r.hi;k++){neg+=r.a[k]<0;mx=max<int64_t>(mx,abs(r.a[k]));}
            uint8_t lh[]={(uint8_t)r.lo,(uint8_t)r.hi};
            fwrite(&r.key,8,1,f); fwrite(lh,1,2,f);
            fwrite(&r.a[r.lo],8,r.hi-r.lo+1,f);
        }
        assert(!fclose(f));
        printf("group=%d/%d rows=%lld edges=%llu negative=%lld maxabs=%lld sec=%.2f\n",g,groups,nr,edges,neg,(long long)mx,chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
    }
}
'''
(w/"s12.cpp").write_text(s)
subprocess.run(["g++","-O3","-std=c++17","-march=native","s12.cpp","-o","s12"],cwd=w,check=True)
mem = int(next(l.split()[1] for l in Path("/proc/meminfo").read_text().splitlines() if l.startswith("MemAvailable:")))*1024
for f in ("/sys/fs/cgroup/memory.max","/sys/fs/cgroup/memory/memory.limit_in_bytes"):
    if os.path.isfile(f):
        v=Path(f).read_text().strip()
        if v.isdigit(): mem=min(mem,int(v))
groups=1 if mem>4_500_000_000 else (4 if mem>1_400_000_000 else 8)
(w/"groups").write_text(str(groups))
print("memory available",mem,"disk free",shutil.disk_usage(w).free,"groups",groups,flush=True)
subprocess.run(["./s12",str(groups),"0",str(groups)],cwd=w,check=True)
```
