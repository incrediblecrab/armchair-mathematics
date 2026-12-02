```python
import pathlib, shutil, subprocess

work = pathlib.Path("/tmp/egz7_56uigkv4")
assert (work/"halves.bin").stat().st_size == 3353*12
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using DP=array<U,15>;
constexpr U ALL=(U(1)<<49)-1;
U nowrap[7], nodes[10], zero14[10], full12[10], surviving;
int cap[49], cnt[49], negs[49], candidate[49], current;
U shift7(U v,int g){
    int x=g%7,y=7*(g/7);
    U w=((v&nowrap[x])<<x)|((v&~nowrap[x])>>(7-x));
    return ((w<<y)&ALL)|(w>>(49-y));
}
void add(DP &d,int g,int n){
    for(int k=min(n,14);k>0;--k) d[k]|=shift7(d[k-1],g);
}
void dfs(const DP &d,int left,int lo){
    ++nodes[left];
    if(d[14]&1){++zero14[left];return;}
    if(d[12]==ALL){++full12[left];return;}
    if(!left){
        if(!surviving) copy(cnt,cnt+49,candidate);
        ++surviving;
        return;
    }
    for(int g=lo;g<49;++g) if(cnt[g]<cap[g]){
        if((d[13]>>negs[g])&1){++nodes[left-1];++zero14[left-1];continue;}
        if((d[12]|shift7(d[11],g))==ALL){++nodes[left-1];++full12[left-1];continue;}
        DP e=d;
        add(e,g,25-left);
        ++cnt[g];dfs(e,left-1,g);--cnt[g];
    }
}
int main(int argc,char **argv){
    FILE *f=fopen(argv[1],"rb"); if(!f) return 1;
    for(int x=0;x<7;++x) for(int g=0;g<49;++g)
        if(g%7+x<7) nowrap[x]|=U(1)<<g;
    for(int g=0;g<49;++g) negs[g]=(7-g%7)%7+7*((7-g/7)%7);
    unsigned char a[12];
    while(fread(a,1,12,f)==12){
        ++current;
        int h[49]={}; for(int g:a) ++h[g];
        DP d{}; d[0]=1; int n=0,r=0;
        for(int g=0;g<49;++g){
            cnt[g]=max(0,2*h[g]-1);
            cap[g]=min(11,2*h[g]+1);
            if(h[g]) ++r;
            for(int j=0;j<cnt[g];++j) add(d,g,++n);
        }
        if(n+r!=24 || r>9) abort();
        dfs(d,r,0);
    }
    printf("half classes=%d surviving completions=%llu\n",current,(unsigned long long)surviving);
    for(int i=9;i>=0;--i) printf("left=%d examined=%llu have14=%llu full12_only=%llu\n",i,
      (unsigned long long)nodes[i],(unsigned long long)zero14[i],(unsigned long long)full12[i]);
    if(surviving){
        printf("first surviving P:");
        for(int g=0;g<49;++g) for(int i=0;i<candidate[g];++i) printf(" %d",g);
        puts("");
    }
}
'''
(work/"complete.cpp").write_text(src)
exe=str(work/"complete")
subprocess.run([shutil.which("g++") or shutil.which("clang++"),"-O3","-std=c++17",
                str(work/"complete.cpp"),"-o",exe],check=True)
run=subprocess.run([exe,str(work/"halves.bin")],capture_output=True,check=True,timeout=265)
print(run.stdout.decode(),end="")
```
