```python
import io, itertools, json, math, os, shutil, subprocess, time, zipfile
from pathlib import Path
import numpy as np

root = Path("/tmp/harborth15_v5ig497g")
archive = root / "surviving_templates.zip"
work = root / "exact_score"
work.mkdir(exist_ok=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
struct alignas(32) D { int v[16][15]; };
struct Entry { D h; U rows; int sorted; };
struct Type {
    vector<array<int,3>> orders;
};
Type types[4096];
int q[5], height[5][3];
void add(D &h, int y, int old) {
    for(int k=min(15,old+1); k; --k) {
        int *a=h.v[k], *b=h.v[k-1];
        for(int t=0;t<y;t++) a[t]+=b[t+15-y];
        for(int t=y;t<15;t++) a[t]+=b[t-y];
    }
}
struct Half {
    vector<int> js;
    bool dual;
    unordered_map<U,vector<Entry>> groups;
    void gen(int i, int pop, const D &h, U rows, int fixed,
             const uint16_t *ids, vector<Entry> &out) {
        if(i==(int)js.size()) {
            out.emplace_back();
            Entry &e=out.back();
            e.rows=rows; e.sorted=fixed;
            if(!dual) { e.h=h; return; }
            for(int k=0;k<=15;k++) {
                const int *b=h.v[15-k];
                int s3[3]={},s5[5]={},s=0;
                for(int t=0;t<15;t++) {
                    s+=b[t]; s3[t%3]+=b[t]; s5[t%5]+=b[t];
                }
                for(int t=0;t<15;t++){
                    int r=(15-t)%15;
                    e.h.v[k][t]=24*b[r]-4*s3[r%3]-6*s5[r%5]+s;
                }
            }
            return;
        }
        int j=js[i];
        const auto &orders=types[ids[j]].orders;
        for(int p=0;p<(int)orders.size();p++) {
            D g=h;
            int n=pop;
            U mask=rows;
            for(int t=0;t<3;t++) {
                int y=height[j][t], c=orders[p][t];
                mask |= U(c)<<(4*y);
                for(int u=0;u<c;u++) add(g,y,n++);
            }
            gen(i+1,n,g,mask,fixed | ((p==0)<<j),ids,out);
        }
    }
    const vector<Entry>& get(const uint16_t *ids) {
        U key=0; int size=1;
        for(int j:js) {
            key=(key<<12)|ids[j];
            size*=types[ids[j]].orders.size();
        }
        auto [it,ins]=groups.try_emplace(key);
        if(ins) {
            it->second.reserve(size);
            D zero{}; zero.v[0][0]=1;
            gen(0,0,zero,0,0,ids,it->second);
        }
        return it->second;
    }
};
static inline int score(const D &a,const D &b, int lo,int hi) {
    int s=0;
    for(int k=lo;k<=hi;k++)
        for(int r=0;r<15;r++) s+=a.v[k][r]*b.v[k][r];
    return s;
}
template<class V> void readval(V &x) {
    if(fread(&x,sizeof x,1,stdin)!=1) abort();
}
int main(int argc,char**argv){
    ofstream out(argv[1],ios::binary);
    out.exceptions(ios::badbit|ios::failbit);
    for(int a=0;a<15;a++) for(int b=a;b<15;b++) for(int c=b;c<15;c++) {
        array<int,3> v={a,b,c};
        auto &o=types[256*a+16*b+c].orders;
        do {o.push_back(v);} while(next_permutation(v.begin(),v.end()));
    }
    for(int j=0;j<5;j++)for(int t=0;t<3;t++)height[j][t]=(6*j+10*t)%15;
    int nq; readval(nq);
    long long templ=0,reps=0,expanded=0,labeled=0, nr[2]={}, ex[2]={}, lab[2]={};
    int best=numeric_limits<int>::max(); U bestrows=0;
    while(nq--){
        int orbit,sz,ds[5]={}; readval(q);readval(orbit);readval(sz);
        vector<array<uint16_t,5>> table(sz);
        if(fread(table.data(),sizeof(table[0]),sz,stdin)!=(size_t)sz)abort();
        for(int j=0;j<5;j++)for(int a=0;a<=14;a++)for(int b=0;b<=14;b++)
            ds[j]+=(q[j]-a-b>=0 && q[j]-a-b<=14);
        long long cost=numeric_limits<long long>::max(); int sel=0;
        for(int m=0;m<32;m++) if(__builtin_popcount((unsigned)m)==2){
            long long l=1,r=1;
            for(int j=0;j<5;j++) ((m>>j&1)?l:r)*=ds[j];
            if(l+r<cost){cost=l+r;sel=m;}
        }
        Half L{},R{}; R.dual=true; L.dual=false;
        int nL=0;
        for(int j=0;j<5;j++) {
            ((sel>>j&1)?L:R).js.push_back(j);
            if(sel>>j&1)nL+=q[j];
        }
        for(auto *g:{&L,&R})
            sort(g->js.begin(),g->js.end(),[](int a,int b){return q[a]>q[b];});
        int lo=max(0,nL-14),hi=min(15,nL);
        for(auto ids:table) {
            int anchor=0,w=1;
            for(int j=0;j<5;j++){
                int m=types[ids[j]].orders.size();
                if(m>w){anchor=j;w=m;}
            }
            const auto &l=L.get(ids.data()), &r=R.get(ids.data());
            const Entry *ls[36], *rs[216]; int nl=0,nrgt=0;
            int abit=1<<anchor;
            for(const auto &e:l)if(!(sel&abit)||(e.sorted&abit))ls[nl++]=&e;
            for(const auto &e:r)if((sel&abit)||(e.sorted&abit))rs[nrgt++]=&e;
            templ++;
            reps+=nl*nrgt;
            expanded+=(long long)nl*nrgt*w;
            labeled+=(long long)nl*nrgt*w*orbit;
            for(int i=0;i<nl;i++)for(int j=0;j<nrgt;j++){
                int s=score(ls[i]->h,rs[j]->h,lo,hi);
                if(s<=0) {
                    int z=(s==0);
                    U mask=ls[i]->rows|rs[j]->rows;
                    nr[z]++; ex[z]+=w; lab[z]+=w*orbit;
                    out.write(reinterpret_cast<const char*>(&mask),sizeof(mask));
                    if(s<best){best=s;bestrows=mask;}
                }
            }
        }
    }
    out.close();
    cout<<templ<<" "<<reps<<" "<<expanded<<" "<<labeled<<" "
        <<nr[0]<<" "<<ex[0]<<" "<<lab[0]<<" "<<nr[1]<<" "<<ex[1]<<" "<<lab[1]<<" "
        <<best<<" "<<bestrows<<"\n";
}
'''
(work/"score.cpp").write_text(src)
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert compiler, "Native C++ compiler unavailable"
subprocess.run([compiler,"-O3","-march=native","-std=c++17",str(work/"score.cpp"),
                "-o",str(work/"score")],check=True)
perms = [tuple((a*j+b)%5 for j in range(5)) for a in range(1,5) for b in range(5)]

def check_score(mask):
    h = [[0]*15 for _ in range(16)]
    h[0][0] = 1
    cy = [(mask>>(4*y))&15 for y in range(15)]
    assert sum(cy)==29 and max(cy)<15
    for y,c in enumerate(cy):
        for _ in range(c):
            for k in range(15,0,-1):
                for t,v in enumerate(h[k-1]):
                    h[k][(t+y)%15] += v
    v=h[15]
    assert sum(v)==math.comb(29,15)
    return 24*v[0]-4*sum(v[::3])-6*sum(v[::5])+sum(v)

driver = r'''
def run_batches(seconds):
    start=time.monotonic()
    with zipfile.ZipFile(archive) as store:
        names=sorted(store.namelist())
        batches=[names[i:i+24] for i in range(0,len(names),24)]
        for idx,batch in enumerate(batches):
            result=work/f"batch_{idx:03}.json"
            if result.exists(): continue
            if time.monotonic()-start>seconds: break
            buf=io.BytesIO()
            buf.write(np.array([len(batch)],dtype="<i4").tobytes())
            for name in batch:
                q=tuple(map(int,name[:-4].split("_")))
                orbit=len({tuple(q[i] for i in p) for p in perms})
                tab=np.load(io.BytesIO(store.read(name)),allow_pickle=False)
                buf.write(np.array([*q,orbit,len(tab)],dtype="<i4").tobytes())
                buf.write(tab.astype("<u2",copy=False).tobytes())
            outfile=work/f"batch_{idx:03}.bin"
            proc=subprocess.run([str(work/"score"),str(outfile)],input=buf.getvalue(),
                                stdout=subprocess.PIPE,check=True)
            data=list(map(int,proc.stdout.split()))
            assert len(data)==12 and outfile.stat().st_size==8*(data[4]+data[7])
            if data[4]+data[7]: assert check_score(data[11])==data[10]
            result.write_text(json.dumps(data))
    records=[json.loads(p.read_text()) for p in sorted(work.glob("batch_*.json"))]
    sums=[sum(col) for col in zip(*(x[:10] for x in records))]
    best=min((x[10],x[11]) for x in records)
    print("Batches completed/total:",len(records),len(batches),
          "; time this pass:",round(time.monotonic()-start,1),flush=True)
    print("templates, normalized scores, all expansions, labeled expansions; "
          "negative (normalized, expanded, labeled); zero (same):",sums,flush=True)
    if best[1]:
        print("Minimum score, row profile:",best[0],[(best[1]>>(4*y))&15 for y in range(15)],flush=True)
    if len(records)==len(batches):
        assert sums[0]==2172116 and sums[2]==2207070177
        assert sums[3]==43028033430-281245815
        print("Exact no-full-row scoring complete.",flush=True)
'''
(work/"driver.txt").write_text(driver)
exec(driver)
run_batches(247)
```
