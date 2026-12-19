```python
from pathlib import Path
import pickle, shutil, subprocess, time, sys

work = Path("/tmp/fiveport-b79te1dm")
lib = pickle.loads((work/"library.pkl").read_bytes())
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler"

# Store exact Pareto frontiers: only profiles with the SAME port colours
# can dominate one another, and a single actual colouring must attain
# every clearance in the dominating profile.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint32_t;
struct Piece {
    int n, m, d[32][32], deg[32]{}, port[5], pos[32];
    U ban[32][4]{}, near1[32]{}, near2[32]{}, chosen[4]{};
    int col[32]{};
    vector<int> order;
    unordered_set<U> exact;
    long long leaves=0;
    void read() {
        cin >> n >> m;
        assert(0<n && n<32);
        for(int i=0;i<n;++i) for(int j=0;j<n;++j) d[i][j]=(i==j?0:100);
        for(int z=0;z<m;++z) {
            int u,v; cin>>u>>v;
            assert(u!=v && d[u][v]==100);
            d[u][v]=d[v][u]=1; ++deg[u];++deg[v];
        }
        int k=0;
        for(int v=0;v<n;++v) {
            pos[v]=-1;
            if(deg[v]==2) {assert(k<5); port[k]=v;pos[v]=k++;}
            else assert(deg[v]==3);
        }
        assert(k==5);
        for(int h=0;h<n;++h)for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            d[i][j]=min(d[i][j],d[i][h]+d[h][j]);
        const int r[4]={1,1,2,3};
        for(int i=0;i<n;++i) {
            for(int j=0;j<n;++j) {
                assert(d[i][j]<100);
                for(int c=0;c<4;++c)if(d[i][j]<=r[c]) ban[i][c]|=1u<<j;
            }
            for(int j=0;j<5;++j) {
                if(d[i][port[j]]<=1)near1[i]|=1u<<j;
                if(d[i][port[j]]<=2)near2[i]|=1u<<j;
            }
        }
        U used=0;
        for(int i=0;i<n;++i) {
            int best=-1,score=-1;
            for(int v=0;v<n;++v)if(!(used>>v&1)) {
                int s=10*__builtin_popcount(used&ban[v][0])+deg[v];
                if(s>score)score=s,best=v;
            }
            order.push_back(best);used|=1u<<best;
        }
    }
    void dfs(int depth,U word,U c2,U d2,U d3) {
        if(depth==n) {
            ++leaves;exact.insert(word|(c2<<10)|(d2<<15)|(d3<<20));return;
        }
        int v=order[depth];U bit=1u<<v;
        for(int c=0;c<4;++c)if(!(chosen[c]&ban[v][c])) {
            chosen[c]|=bit;
            U w=pos[v]<0?word:(word|(U(c)<<(2*pos[v])));
            dfs(depth+1,w,c==2?(c2&~near1[v]):c2,
                c==3?(d2&~near1[v]):d2,c==3?(d3&~near2[v]):d3);
            chosen[c]^=bit;
        }
    }
    vector<U> frontier() {
        vector<U> row[1024], ans;
        for(U a:exact)row[a&1023].push_back(a>>10);
        for(U w=0;w<1024;++w) {
            auto &t=row[w];
            sort(t.begin(),t.end(),[](U a,U b){
                int x=__builtin_popcount(a), y=__builtin_popcount(b);
                return x!=y ? x>y : a>b;
            });
            vector<U> kept;
            for(U a:t) {
                bool dominated=false;
                for(U b:kept)if((a&b)==a){dominated=true;break;}
                if(!dominated){kept.push_back(a);ans.push_back(w|(a<<10));}
            }
        }
        sort(ans.begin(),ans.end());
        return ans;
    }
};
int main(int argc,char**argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    ofstream out(argv[1],ios::binary);
    int N;cin>>N;
    long long L=0,S=0,F=0;size_t lo=1000000,hi=0;
    for(int z=0;z<N;++z){
        Piece a;a.read();a.dfs(0,0,31,31,31);
        auto b=a.frontier();U count=b.size();
        out.write((char*)&count,4);out.write((char*)b.data(),4*count);
        L+=a.leaves;S+=a.exact.size();F+=count;
        lo=min(lo,b.size());hi=max(hi,b.size());
    }
    assert(out.good());
    cout<<"pieces "<<N<<" colourings "<<L<<" exact_profiles "<<S
        <<" maximal_profiles "<<F<<" range "<<lo<<".."<<hi<<endl;
}
'''
(work/"profiles.cpp").write_text(src)
subprocess.run([compiler,"-O3","-std=c++17",str(work/"profiles.cpp"),"-o",str(work/"profiles")],check=True)
for n in sorted(lib):
    data = [str(len(lib[n]))]
    for e in lib[n]:
        data.append(" ".join(map(str,[n,len(e),*(v for pair in e for v in pair)])))
    start=time.monotonic()
    run=subprocess.run([str(work/"profiles"),str(work/f"p{n}.bin")],
                       input="\n".join(data),text=True,capture_output=True,check=True)
    print("order",n,run.stdout.strip(),"seconds",round(time.monotonic()-start,2),flush=True)
```

