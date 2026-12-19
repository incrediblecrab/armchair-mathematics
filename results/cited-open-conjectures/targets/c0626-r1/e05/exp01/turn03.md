```python
import pathlib, shutil, subprocess, tempfile

work = pathlib.Path("/tmp/egz7_56uigkv4")
assert (work/"halves.bin").stat().st_size == 3353*12
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using DP=array<U,15>;
constexpr U ALL=(U(1)<<49)-1;
U nowrap[7], nodes=0, rootcuts=0, surviving=0;
int cnt[49], cap[49], negs[49], firstP[49];
inline U sh(U v,int g){
    int x=g%7,y=7*(g/7);
    U w=((v&nowrap[x])<<x)|((v&~nowrap[x])>>(7-x));
    return ((w<<y)&ALL)|(w>>(49-y));
}
inline void add(DP &d,int g,int n){
    for(int k=min(n,14);k>0;--k) d[k]|=sh(d[k-1],g);
}
// A full k-layer rules out every completion if it can be padded to 12 or 14.
inline bool cut(const DP &d,int left){
    if(d[14]&1) return true;
    for(int k=12-left;k<=14;++k)
        if((k<=12 || k>=14-left) && d[k]==ALL) return true;
    return false;
}
void dfs(const DP &d,int left,int lo){
    ++nodes;
    if(!left){
        if(!surviving) copy(cnt,cnt+49,firstP);
        ++surviving;return;
    }
    int mid=(25-left)/2;
    U poss=0;
    int capacity=0;
    for(int g=lo;g<49;++g){
        if(cnt[g]==cap[g] || ((d[13]>>negs[g])&1)) continue;
        if((d[mid]|sh(d[mid-1],g))==ALL) continue;
        if((d[12]|sh(d[11],g))==ALL) continue;
        poss|=U(1)<<g;
        capacity+=cap[g]-cnt[g];
    }
    if(capacity<left) return;
    while(poss && capacity>=left){
        int g=__builtin_ctzll(poss); poss&=poss-1;
        capacity-=cap[g]-cnt[g];
        DP e=d;add(e,g,25-left);
        if(cut(e,left-1)) continue;
        ++cnt[g];dfs(e,left-1,g);--cnt[g];
    }
}
int main(int argc,char **argv){
    FILE *f=fopen(argv[1],"rb");if(!f) return 1;
    int start=atoi(argv[2]),stop=atoi(argv[3]),seconds=atoi(argv[4]);
    fseek(f,12*start,SEEK_SET);
    for(int x=0;x<7;++x) for(int g=0;g<49;++g)
        if(g%7+x<7) nowrap[x]|=U(1)<<g;
    for(int g=0;g<49;++g) negs[g]=(7-g%7)%7+7*((7-g/7)%7);
    auto t0=chrono::steady_clock::now();
    unsigned char a[12];int i=start;
    for(;i<stop && fread(a,1,12,f)==12;++i){
        int h[49]={};for(int g:a) ++h[g];
        DP d{};d[0]=1;int n=0,r=0;
        for(int g=0;g<49;++g){
            cnt[g]=max(0,2*h[g]-1);cap[g]=min(11,2*h[g]+1);
            if(h[g]) ++r;
            for(int j=0;j<cnt[g];++j) add(d,g,++n);
        }
        if(cut(d,r)) ++rootcuts;
        else dfs(d,r,0);
        if(surviving || chrono::duration<double>(chrono::steady_clock::now()-t0).count()>seconds){
            ++i;break;
        }
    }
    printf("half indices [%d,%d), root cuts %llu, uncut nodes %llu, surviving completions %llu, seconds %.3f\n",
       start,i,(unsigned long long)rootcuts,(unsigned long long)nodes,(unsigned long long)surviving,
       chrono::duration<double>(chrono::steady_clock::now()-t0).count());
    if(surviving){
        printf("survivor:");
        for(int g=0;g<49;++g) for(int j=0;j<firstP[g];++j) printf(" %d",g);
        puts("");
    }
}
'''
(work/"padded.cpp").write_text(src)
exe=str(work/"padded")
subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                str(work/"padded.cpp"),"-o",exe],check=True)
p=subprocess.run([exe,str(work/"halves.bin"),"0","3353","95"],capture_output=True,timeout=140)
print(p.returncode,p.stdout.decode(),p.stderr.decode())
```
