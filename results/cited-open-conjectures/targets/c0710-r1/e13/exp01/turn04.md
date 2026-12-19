```python
import os, shutil, subprocess, tempfile
from collections import Counter
from itertools import combinations
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>
using namespace std;
using Row = array<int,13>;
struct alignas(64) Bits { uint64_t w[32]{}; };
Bits edge[1024];
mt19937 rng(571311);
int ri(int n){return uniform_int_distribution<int>(0,n-1)(rng);}
int norm(int v){return ((v&1)?(v^2047):v)>>1;}
inline void add(Bits &a,Bits &b,const Bits &t){
    for(int z=0;z<32;z++){b.w[z]|=a.w[z]&t.w[z]; a.w[z]|=t.w[z];}
}
inline int score(const Bits &b){
    int n=0;
    for(int z=0;z<16;z++) n+=__builtin_popcountll(b.w[z]&b.w[z+16]);
    return n;
}
int eval(const Row &r){
    Bits a,b;
    for(int i=1;i<13;i++)for(int j=0;j<i;j++)add(a,b,edge[r[i]^r[j]]);
    return score(b);
}
int update(Row &r,int i,double temp){
    Bits a,b;
    int fixed[12],n=0;
    for(int j=0;j<13;j++)if(j!=i)fixed[n++]=r[j];
    for(int j=1;j<12;j++)for(int k=0;k<j;k++)add(a,b,edge[fixed[j]^fixed[k]]);
    int sc[1024],mn=1025;
    for(int x=0;x<1024;x++){
        Bits p=a,q=b;
        for(int y:fixed)add(p,q,edge[x^y]);
        sc[x]=score(q);
        if(find(fixed,fixed+12,x)!=fixed+12)sc[x]=2000;
        mn=min(mn,sc[x]);
    }
    int chosen=-1; double total=0;
    double wt[81]; for(int d=0;d<=80;d++)wt[d]=exp(-d/temp);
    for(int x=0;x<1024;x++)if(sc[x]-mn<=80){
        double w=wt[sc[x]-mn];total+=w;
        if(generate_canonical<double,32>(rng)*total<w)chosen=x;
    }
    r[i]=chosen;return sc[chosen];
}
void perturb(Row &r,int strength){
    for(int s=0;s<strength;s++){
        int typ=ri(6),i=ri(13),j=ri(13),a=ri(11),b=ri(11);
        if(typ==0){r[i]=ri(1024);}
        if(typ==1 || typ==2){r[i]=norm((r[i]<<1)^(1<<a));}
        if(typ==3){
            for(int t=0;t<13;t++)if(ri(3)==0){
                int v=r[t]<<1;
                if(((v>>a)^(v>>b))&1)r[t]=norm(v^(1<<a)^(1<<b));
            }
        }
        if(typ==4){
            for(int t=0;t<13;t++){
                int v=r[t]<<1;
                if(((v>>a)^__builtin_parity((unsigned)v))&1)
                    r[t]=norm(v^(1<<a));
            }
        }
        if(typ==5) {
            int mask=ri(1024),d=mask&(r[i]^r[j]);r[i]^=d;r[j]^=d;
        }
    }
}
int main(){
    for(int d=0;d<1024;d++)for(int j=0;j<1024;j++){
        int s=j<<1,t=s^2047,v=d<<1;
        if((v&s)==0 || (v&s)==s)edge[d].w[j/64]|=1ull<<(j%64);
        if((v&t)==0 || (v&t)==t)edge[d].w[16+j/64]|=1ull<<(j%64);
    }
    Row pal{};int mask=0;for(int t:{1,3,4,5,9})mask|=1<<t;
    for(int t=0;t<11;t++)pal[t+1]=norm(((mask<<t)|(mask>>(11-t)))&2047);
    vector<Row> starts,elite;
    for(int x=0;x<1024;x++){pal[12]=x;if(eval(pal)==6)starts.push_back(pal);}
    int best=1025,updates=0,runs=0;int hist[1025]{};
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    auto record=[&](const Row &r,int sc){
        if(sc<best){
            best=sc;elite.clear();
            printf("BEST %d",best);for(int x:r)printf(" %d",x<<1);printf("\n");fflush(stdout);
        }
        if(sc==best){
            if(elite.size()<128)elite.push_back(r);else if(!ri(20))elite[ri(128)]=r;
        }
    };
    record(starts[0],6);
    while(best && elapsed()<223){
        Row r;int mode=ri(10);
        if(mode<3){for(auto &x:r)x=ri(1024);}
        else if(mode<6){r=starts[ri(starts.size())];perturb(r,1+ri(7));}
        else {r=elite[ri(elite.size())];perturb(r,1+ri(7));}
        int local=1025,stale=0;Row base=r;
        for(int sweep=0;sweep<28 && best && elapsed()<223;sweep++){
            int ord[13];for(int i=0;i<13;i++)ord[i]=i;
            shuffle(ord,ord+13,rng);
            double temp=(sweep%7<3)?(0.13+0.12*ri(4)):(0.6+0.35*ri(7));
            bool improved=false;
            for(int i:ord){
                int sc=update(r,i,temp);updates++;record(r,sc);
                if(sc<local){local=sc;base=r;improved=true;}
                if(!best)break;
            }
            if(improved)stale=0;
            else if(++stale>=4){r=base;perturb(r,2+ri(5));stale=0;}
        }
        hist[local]++;runs++;
    }
    printf("RUNS %d UPDATES %d LOCAL",runs,updates);
    for(int i=0;i<=1024;i++)if(hist[i])printf(" %d:%d",i,hist[i]);
    printf("\n");
}
'''
cc = next((shutil.which(x) for x in ("g++", "clang++", "c++") if shutil.which(x)), None)
if cc is None:
    print("No native compiler; row-neighborhood search not run.")
else:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p/"s.cpp").write_text(src)
        subprocess.run([cc, "-O3", "-march=native", "-std=c++17",
                        str(p/"s.cpp"), "-o", str(p/"s")], check=True)
        out = subprocess.check_output([str(p/"s")], text=True, timeout=250)
    print(out, end="")
    lines = [line.split() for line in out.splitlines() if line.startswith("BEST ")]
    sc, *rows = map(int, lines[-1][1:])
    hist = Counter()
    for s in range(0, 2048, 2):
        def collisions(u):
            bins = Counter(min(x & u, (~x) & u) for x in rows)
            return sum(v*(v-1)//2 for v in bins.values())
        hist[min(collisions(s), collisions(2047 ^ s))] += 1
    assert len(rows) == 13 and sum(n for k,n in hist.items() if k >= 2) == sc
    print("Independent projection histogram for best matrix:", sorted(hist.items()))
    if sc:
        print("Positive defect; not a witness or an exclusion.")
```
