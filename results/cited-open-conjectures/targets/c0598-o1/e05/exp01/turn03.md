```python
from pathlib import Path
import sys, subprocess, shutil, time
import numpy as np

work = Path("/tmp/a5p6_6j1cucxs")
if not (work / "core.py").is_file():
    print("Previous workspace did not persist; rebuild the group tables in the next run.")
else:
    sys.path.insert(0, str(work))
    from core import *
    compiler = shutil.which("g++") or shutil.which("clang++")
    print("compiler", compiler, "involution fibers", len(REPS), flush=True)
    if compiler:
        def init(x):
            if isinstance(x, (list, tuple)):
                return "{" + ",".join(map(init, x)) + "}"
            return str(x) + ("ULL" if x >= 2**31 else "")
        (work/"data.h").write_text("\n".join(
            f"static const {t} {name}={init(value)};" for t,name,value in [
                ("U64","row[37][60]",rows), ("U64","diff[60][60]",TB),
                ("int","tri[][3]",TRI), ("U64","wit[][57]",WIT),
                ("U64","gen[]",GEN)]))
        data=np.load(work/"seeds.npz")
        np.column_stack((data["E"],data["D"])).astype(np.uint64).tofile(work/"seed.bin")
        (work/"scan.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <utility>
using U64=uint64_t;
#include "data.h"
constexpr U64 F=(1ULL<<60)-1, IV=(1ULL<<15)-1, L=(1ULL<<22)-1;
constexpr int NW=1<<16;
U64 live[NW], on[64], off[64], A[60], Q[60], N[60], base[60];
U64 tab[3][256][60];
std::vector<std::pair<U64,U64>> seeds;
int bit(U64 x){return __builtin_ctzll(x);}
int pop(U64 x){return __builtin_popcountll(x);}
void cut(unsigned e,unsigned d){
    assert(!(e&d));
    U64 keep=~(on[e&63]&off[d&63]);
    unsigned p=e>>6, free=(NW-1)&~((e|d)>>6), s=free;
    for(;;){live[p|s]&=keep; if(!s)break; s=(s-1)&free;}
}
void fill(unsigned m){
    for(int v=0;v<60;++v){
        A[v]=base[v]|tab[0][m&255][v]|tab[1][(m>>8)&255][v]|tab[2][m>>16][v];
        N[v]=A[v]|(1ULL<<v); Q[v]=F^N[v];
    }
}
int path[6]={0};
bool extend(int depth,U64 allowed){
    int v=path[depth-1];
    U64 z=A[v]&allowed;
    if(depth==5){
        if(!z)return false;
        path[5]=bit(z); return true;
    }
    U64 rest=allowed&Q[v];
    for(;z;z&=z-1){path[depth]=bit(z); if(extend(depth+1,rest))return true;}
    return false;
}
void domcut(int t,unsigned iv,int first){
    std::vector<unsigned> req;
    for(U64 w:wit[t]) if(!(w&iv)) req.push_back(w>>15);
    std::sort(req.begin(),req.end(),[](unsigned a,unsigned b){
        return pop(a)!=pop(b)?pop(a)<pop(b):a<b;
    });
    std::vector<unsigned> mins;
    for(unsigned w:req){
        bool redundant=false;
        for(unsigned v:mins)if((v&w)==v){redundant=true;break;}
        if(!redundant)mins.push_back(w);
    }
    std::vector<std::pair<unsigned,U64>> terms;
    for(unsigned w:mins)terms.emplace_back(w>>6,off[w&63]);
    for(int j=first;j<NW;++j)if(live[j]){
        U64 ok=0, old=live[j];
        for(auto [h,lo]:terms)if(!(h&j)){
            ok|=lo; if(!(old&~ok))break;
        }
        live[j]=old&ok;
    }
}
void scan(unsigned iv){
    std::fill(live,live+NW,~0ULL);
    std::fill(base,base+60,0);
    for(int j=0;j<15;++j)if(iv>>j&1)
        for(int v=0;v<60;++v)base[v]|=row[j][v];
    for(U64 g:gen)if(!(g&iv))cut(0,g>>15);
    std::vector<U64> clauses;
    for(auto [e,d]:seeds)if(!(e&IV&~U64(iv))&&!(d&iv))
        clauses.push_back((e>>15)|((d>>15)<<22));
    std::sort(clauses.begin(),clauses.end());
    clauses.erase(std::unique(clauses.begin(),clauses.end()),clauses.end());
    for(U64 c:clauses)cut(c&L,c>>22);
    unsigned after=0, paths=0, doms=0, good=0;
    for(U64 x:live)after+=pop(x);
    for(int j=0;j<NW;++j)while(live[j]){
        int lo=bit(live[j]);
        unsigned m=(unsigned(j)<<6)|lo;
        U64 full=(U64(m)<<15)|iv;
        fill(m);
        int dom=-1;
        for(unsigned k=0;k<sizeof(tri)/sizeof(tri[0]);++k)
            if((N[0]|N[tri[k][1]]|N[tri[k][2]])==F){dom=k;break;}
        if(dom>=0){
            ++doms; domcut(dom,iv,j);
        }else if(extend(1,F^1)){
            U64 e=0,d=0;
            for(int a=0;a<6;++a)for(int b=a+1;b<6;++b)
                (b==a+1?e:d)|=diff[path[a]][path[b]];
            assert((e&full)==e && !(d&full));
            ++paths;cut(e>>15,d>>15);
        }else{
            ++good;printf("G %llu\n",(unsigned long long)full);
            live[j]&=live[j]-1;
        }
        assert(!(live[j]&(1ULL<<lo)));
    }
    printf("F %u %u %u %u %u\n",iv,after,doms,paths,good);fflush(stdout);
}
int main(){
    FILE *f=fopen("seed.bin","rb");assert(f);
    U64 z[2];while(fread(z,sizeof(U64),2,f)==2)seeds.emplace_back(z[0],z[1]);fclose(f);
    for(int a=0;a<64;++a)for(int i=0;i<64;++i){
        if((i&a)==a)on[a]|=1ULL<<i;
        if(!(i&a))off[a]|=1ULL<<i;
    }
    for(int k=0;k<3;++k)for(int m=1;m<(1<<std::min(8,22-8*k));++m)
        for(int v=0;v<60;++v)
            tab[k][m][v]=tab[k][m&(m-1)][v]|row[15+8*k+bit(m)][v];
    unsigned iv;while(scanf("%u",&iv)==1)scan(iv);
}
''')
        p=subprocess.run([compiler,"-O3","-std=c++17","scan.cpp","-o","scan"],cwd=work,
                         capture_output=True,text=True)
        if p.returncode: print(p.stderr[:3000])
        else:
            ids=[0,1,2,10,40,120,195,260,350,len(REPS)-1]
            t=time.monotonic()
            try:
                out=subprocess.run([str(work/"scan")],cwd=work,
                        input="".join(f"{REPS[i][0]}\n" for i in ids),text=True,
                        stdout=subprocess.PIPE,timeout=195,check=True).stdout
            except subprocess.TimeoutExpired as e:
                out=(e.stdout or b"").decode()
                print("pilot timed out after finishing only the F records below")
            (work/"pilot.out").write_text(out)
            print("F records: involution mask, assignments after seeds/connectivity,",
                  "domination constraints applied, new P6 clauses, P6-free survivors")
            print("\n".join(line for line in out.splitlines() if line.startswith("F ")))
            print("survivor masks (first 20)",[line for line in out.splitlines() if line.startswith("G ")][:20])
            print("elapsed",round(time.monotonic()-t,2),flush=True)
```
