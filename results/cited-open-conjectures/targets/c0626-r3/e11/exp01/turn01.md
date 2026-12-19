```python
import itertools as it, math, shutil, subprocess, tempfile
from collections import Counter
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="egz45_", dir=".")).resolve()
perms = list(it.permutations(range(4)))
actions = [[sum(((m >> i) & 1) << p[i] for i in range(4)) for m in range(16)] for p in perms]
cores = []
for b in it.combinations_with_replacement(range(16), 6):
    if sum(m.bit_count() for m in b) != 10:
        continue
    orbit = {tuple(sorted(a[m] for m in b)) for a in actions}
    if b == min(orbit):
        w = len(orbit) * math.factorial(6) // math.prod(math.factorial(n) for n in Counter(b).values())
        cores.append((*b, w))
assert sum(c[-1] for c in cores) == math.comb(24, 10)
(work/"cores").write_text("".join(" ".join(map(str, c))+"\n" for c in cores))
print("work", work, "core orbits", len(cores), "labelled cores", sum(c[-1] for c in cores), flush=True)

# Exact first screen: a universal 45-witness has integer row and column
# totals 9R and 9C, each summing to 45. For fixed totals, the cut test below
# is necessary and sufficient by integral capacitated bipartite flow.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using R4=array<int,4>; using C6=array<int,6>;
vector<array<int,16>> rq;
vector<C6> cq;
int a[4][6], cs[6], rs[4], avail[16][6];
void columns(C6 c,int j,int left) {
    if(j==5){ c[j]=left; cq.push_back(c); return; }
    for(int t=0;t<=left;t++){ c[j]=t; columns(c,j+1,left-t); }
}
bool feasible(){
    int sr=0,sc=0;
    for(int i=0;i<4;i++) sr+=rs[i]/9;
    for(int j=0;j<6;j++) sc+=cs[j]/9;
    if(min(sr,sc)<5) return false;
    vector<int> ri;
    for(int k=0;k<(int)rq.size();k++){
        bool ok=true;
        for(int i=0;i<4;i++) if(rq[k][1<<i]>rs[i]) {ok=false;break;}
        if(ok)ri.push_back(k);
    }
    for(int s=1;s<15;s++) {
        int i=__builtin_ctz(s);
        for(int j=0;j<6;j++)avail[s][j]=avail[s&(s-1)][j]+a[i][j];
    }
    for(const C6 &c:cq){
        bool ok=true;
        for(int j=0;j<6;j++)if(9*c[j]>cs[j]){ok=false;break;}
        if(!ok)continue;
        int cap[16];
        for(int s=1;s<15;s++){
            cap[s]=0;
            for(int j=0;j<6;j++)cap[s]+=min(9*c[j],avail[s][j]);
        }
        for(int k:ri){
            int s=1;
            while(s<15 && rq[k][s]<=cap[s])s++;
            if(s==15)return true;
        }
    }
    return false;
}
int main(){
    columns({},0,5);
    for(int x=0;x<=5;x++)for(int y=0;y<=5-x;y++)for(int z=0;z<=5-x-y;z++){
        R4 r={x,y,z,5-x-y-z};array<int,16> q={};
        for(int s=1;s<16;s++)q[s]=q[s&(s-1)]+9*r[__builtin_ctz(s)];
        rq.push_back(q);
    }
    ifstream in("cores");ofstream out("margin_misses"),profile("profile");
    C6 b;int w,id=0,ncoremiss=0,nextcore=0;
    long long total=0, misses=0,rawmiss=0;
    array<long long,6> byDistinct={};
    while(in>>b[0]>>b[1]>>b[2]>>b[3]>>b[4]>>b[5]>>w){
        fill(rs,rs+4,0);fill(cs,cs+6,0);
        vector<int> empty;
        for(int i=0;i<4;i++)for(int j=0;j<6;j++){
            a[i][j]=8*((b[j]>>i)&1);
            rs[i]+=a[i][j];cs[j]+=a[i][j];
            if(!a[i][j])empty.push_back(6*i+j);
        }
        assert(empty.size()==14); total+=8568LL*w;
        if(!feasible()){
            ncoremiss++;
            int ext[5],n=0;
            auto dfs=[&](auto&& self,int depth,int start)->void{
                if(depth==5){
                    if(feasible())return;
                    n++;int distinct=1;
                    out<<id;
                    for(int d=0;d<5;d++){
                        out<<' '<<ext[d];
                        if(d && ext[d]!=ext[d-1])distinct++;
                    }
                    out<<'\n';byDistinct[distinct]+=w;
                    return;
                }
                for(int h=start;h<14;h++){
                    int e=empty[h],i=e/6,j=e%6;ext[depth]=e;
                    a[i][j]++;rs[i]++;cs[j]++;
                    self(self,depth+1,h);
                    a[i][j]--;rs[i]--;cs[j]--;
                }
            };
            dfs(dfs,0,0);
            if(n)nextcore++;
            rawmiss+=n;misses+=1LL*n*w;
            profile<<id<<' '<<n<<'\n';
        }
        id++;
    }
    cout<<"cores missing zero margin before extension "<<ncoremiss
        <<"; cores still represented after extension "<<nextcore<<'\n';
    cout<<"labelled 85-term tables "<<total<<"; without a divisible-margin 45-selection "<<misses
        <<"; with one "<<total-misses<<'\n';
    cout<<"miss records (one representative per core, all its extensions) "<<rawmiss<<'\n';
    cout<<"labelled misses by number of occupied extension cells:";
    for(int i=1;i<=5;i++)cout<<' '<<byDistinct[i];cout<<'\n';
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler:
    (work/"screen.cpp").write_text(src)
    subprocess.run([compiler, "-O3", "-std=c++17", "screen.cpp", "-o", "screen"], cwd=work, check=True)
    subprocess.run([str(work/"screen")], cwd=work, check=True, timeout=250)
    profile = [tuple(map(int, x.split())) for x in (work/"profile").read_text().splitlines()]
    print("largest residual branches (id, extension count, six column masks):",
          [(h,n,cores[h][:6]) for h,n in sorted(profile,key=lambda x:-x[1])[:10]])
else:
    print("No C++ compiler; core catalogue saved for a NumPy cut screen.")
```
