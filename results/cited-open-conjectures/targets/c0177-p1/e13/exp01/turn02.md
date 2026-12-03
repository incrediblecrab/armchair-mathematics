```python
from pathlib import Path
import subprocess, time, pickle
import networkx as nx

w = next(Path.cwd().glob("petersen10_*/reference.py")).parent
(w/"census.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
struct G{
    int n=0; array<U,16> a{};
    void flip(int x,int y){a[x]^=1u<<y; a[y]^=1u<<x;}
    vector<pair<int,int>> edges()const{
        vector<pair<int,int>> E;
        for(int i=0;i<n;i++) for(U b=(a[i]>>(i+1))<<(i+1);b;b&=b-1)E.emplace_back(i,lb(b));
        return E;
    }
};
using Keys=array<uint64_t,16>;
struct Item{G g; Keys k;};
uint64_t mix(uint64_t a,uint64_t b){return (a^b)*1099511628211ULL;}
bool keys(const G&g,Keys&k){
    for(int v=0;v<g.n;v++){
        U seen=1u<<v, fringe=seen;
        uint64_t h=1;
        while(fringe){
            U next=0;int in=0,prev=0;
            for(U b=fringe;b;b&=b-1){
                U q=g.a[lb(b)]; next|=q;
                in+=pc(q&fringe);prev+=pc(q&(seen^fringe));
            }
            h=mix(h,pc(fringe)+32*in+2048*prev);
            fringe=next&~seen;seen|=fringe;
        }
        if(pc(seen)!=g.n)return false;
        k[v]=h;
    }
    return true;
}
bool iso(const G&g,const G&f,array<U,16> cand,U left){
    if(!left)return true;
    int x=-1,m=100;
    for(U q=left;q;q&=q-1){int i=lb(q),j=pc(cand[i]);if(j<m){m=j;x=i;}}
    if(!m)return false;
    left^=1u<<x;
    for(U q=cand[x];q;q&=q-1){
        int y=lb(q);auto c=cand;bool ok=true;
        for(U b=left;b;b&=b-1){
            int i=lb(b);c[i]&=(g.a[x]>>i&1)?f.a[y]:~(f.a[y]|(1u<<y));
            if(!c[i]){ok=false;break;}
        }
        if(ok && iso(g,f,c,left))return true;
    }
    return false;
}
vector<Item> data[17];
unordered_map<uint64_t,vector<int>> bins[17];
void add(G const&g){
    int n=g.n;
    Keys k{},s;
    if(!keys(g,k))return;
    s=k;sort(s.begin(),s.begin()+n);
    uint64_t h=0;for(int i=0;i<n;i++)h=mix(h,s[i]);
    auto &bucket=bins[n][h];
    for(int id:bucket){
        auto &f=data[n][id];array<U,16> c{};bool ok=true;
        for(int i=0;i<n;i++){
            for(int j=0;j<n;j++)if(k[i]==f.k[j])c[i]|=1u<<j;
            if(!c[i]){ok=false;break;}
        }
        if(ok && iso(g,f.g,c,(1u<<n)-1))return;
    }
    bucket.push_back(data[n].size());data[n].push_back({g,k});
}
int main(){
    int target[]={0,0,1,2,5,19,85,509,4060};
    G k;k.n=4;for(int i=0;i<4;i++)k.a[i]=15^(1u<<i);add(k);
    for(int n=6;n<=16;n+=2){
        for(auto &t:data[n-2]){
            auto E=t.g.edges();
            for(unsigned i=0;i<E.size();i++)for(unsigned j=0;j<i;j++){
                auto [a,b]=E[i];auto [c,d]=E[j];G g=t.g;g.n=n;
                int x=n-2,y=n-1;
                g.flip(a,b);g.flip(c,d);g.flip(x,a);g.flip(x,b);
                g.flip(y,c);g.flip(y,d);g.flip(x,y);add(g);
            }
        }
        for(auto&t:data[n-4])for(auto [a,b]:t.g.edges()){
            G g=t.g;g.n=n;int x=n-4,y=n-3,z=n-2,v=n-1;
            g.flip(a,b);g.flip(a,x);g.flip(x,y);g.flip(x,z);g.flip(y,z);
            g.flip(y,v);g.flip(z,v);g.flip(v,b);add(g);
        }
        // Fill exceptional cases using simple connected degree-preserving switches.
        int init=data[n].size();
        for(size_t id=0;id<data[n].size() && int(data[n].size())<target[n/2];id++){
            G g=data[n][id].g;auto E=g.edges();
            for(unsigned i=0;i<E.size();i++)for(unsigned j=0;j<i;j++){
                auto [a,b]=E[i];auto [c,d]=E[j];if(a==c||a==d||b==c||b==d)continue;
                for(int rep=0;rep<2;rep++,swap(c,d)){
                    if((g.a[a]>>c&1)||(g.a[b]>>d&1))continue;
                    G f=g;f.flip(a,b);f.flip(c,d);f.flip(a,c);f.flip(b,d);add(f);
                }
            }
        }
        fprintf(stderr,"%d: %d by insertions, %zu final\n",n,init,data[n].size());
        assert(int(data[n].size())==target[n/2]);
    }
    for(int n=4;n<=16;n+=2)for(auto &t:data[n]){
        printf("%d",n);for(int i=0;i<n;i++)printf(" %u",t.g.a[i]);puts("");
    }
}
''')
t=time.monotonic()
subprocess.run(["g++","-std=c++17","-O3","-o",str(w/"census"),str(w/"census.cpp")],check=True)
with (w/"cubic.txt").open("w") as f:
    run=subprocess.run([str((w/"census").resolve())],stdout=f,stderr=subprocess.PIPE,text=True,check=True)
print(run.stderr)
from collections import Counter
cnt=Counter()
disc=Counter()
for line in (w/"cubic.txt").read_text().splitlines():
    n,*adj=map(int,line.split())
    G=nx.Graph()
    G.add_edges_from((i,j) for i in range(n) for j in range(i) if adj[i]>>j&1)
    assert len(G)==n and nx.is_connected(G) and all(d==3 for _,d in G.degree())
    cnt[n]+=1
    disc[n]+=len(list(nx.articulation_points(G)))
print("Bases by order:",dict(cnt))
print("Disconnected deletions:",dict(disc))
print("Connected deletions:",sum(n*k-disc[n] for n,k in cnt.items()),"seconds",round(time.monotonic()-t,2))
```
