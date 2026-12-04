```python
from pathlib import Path
import subprocess, tempfile, time

work = Path("/tmp/tprop9-l4t_yl5j")
assert (work / "experiment.py").is_file()
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using B = array<uint64_t,8>;
bool sub(const B&a,const B&b) {
    for(int k=0;k<8;k++) if(a[k]&~b[k]) return false;
    return true;
}
bool bit(const B&a,int m) {return (a[m>>6]>>(m&63))&1;}
int sizeB(const B&a) {int n=0; for(auto w:a)n+=__builtin_popcountll(w); return n;}
struct Node {B a; int n;};
vector<B> minimal(vector<B>& v) {
    sort(v.begin(),v.end());
    v.erase(unique(v.begin(),v.end()),v.end());
    vector<Node> q; q.reserve(v.size());
    for(const B&a:v) q.push_back({a,sizeB(a)});
    sort(q.begin(),q.end(),[](const Node&x,const Node&y){return x.n<y.n;});
    vector<B> r;
    for(const auto& x:q) {
        bool dominated=false;
        for(const auto& a:r) if(sub(a,x.a)){dominated=true;break;}
        if(!dominated) r.push_back(x.a);
    }
    return r;
}
int main(int argc,char**argv){
    int c=atoi(argv[1]);
    // W is the support of a magnitude superlevel set. Entries on W are one.
    // Its largest eligible repair at a prefix is either zero or one.
    array<B,512> indicator{};
    for(int w=0;w<512;w++) for(int m=0;m<512;m++){
        int d=0,r=0; bool pass=true;
        for(int j=0;j<9;j++) if((w>>j)&1){
            int owned=(m>>j)&1, chore=(c>>j)&1;
            d+=(1-3*owned)*(chore?-1:1);
            if(owned==chore) r=1;
            if(d>3*r){pass=false;break;}
        }
        if(pass) indicator[w][m>>6]|=uint64_t(1)<<(m&63);
    }
    // A total order gives a chain of W. The largest eligible item simultaneously
    // attains the repair in all chain generators at each fixed prefix and mask.
    // Retaining inclusion-minimal intersections covers every magnitude ordering.
    vector<vector<B>> dp(512);
    dp[0].push_back(indicator[0]); size_t peak=0;
    for(int w=1;w<512;w++){
        vector<B> next;
        for(int u=w;u;u&=u-1){
            int p=w^(u&-u);
            for(const B& old:dp[p]){
                B a; for(int k=0;k<8;k++) a[k]=old[k]&indicator[w][k];
                next.push_back(a);
            }
        }
        dp[w]=minimal(next); peak=max(peak,dp[w].size());
    }
    const auto& menus=dp[511];
    FILE* f=fopen(argv[2],"wb"); if(!f) return 2;
    for(const B& a:menus) if(fwrite(a.data(),8,8,f)!=8) return 3;
    if(fclose(f))return 4;
    int lo=512,hi=0;
    for(const B&a:menus){lo=min(lo,sizeB(a));hi=max(hi,sizeB(a));}
    printf("mask %d: minimal row menus %zu, cardinalities %d..%d, peak %zu\n",
           c,menus.size(),lo,hi,peak);
}
'''
source = work / "cone9.cpp"
source.write_text(cpp)
exe = work / "cone9"
subprocess.run(["c++","-O3","-std=c++17",str(source),"-o",str(exe)],check=True)
for c in (191,447,247,503,251,507,170,341):
    start=time.monotonic()
    out=subprocess.run([str(exe),str(c),str(work/f"rows{c}.bin")],capture_output=True,
                       text=True,timeout=32,check=True)
    print(out.stdout.strip(), "seconds",round(time.monotonic()-start,2),flush=True)
```
