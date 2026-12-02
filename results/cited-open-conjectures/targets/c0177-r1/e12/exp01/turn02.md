```python
from pathlib import Path
import subprocess, time, sys
w = Path("/tmp/packing-kernel-kr89lzqr")
assert (w / "search.py").is_file()
(w / "kernels.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using H=uint64_t;
struct G {
    int n=0;
    array<unsigned,16> a{};
    array<H,16> h{};
    void edge(int u,int v) {a[u]^=1u<<v;a[v]^=1u<<u;}
    bool connected(int avoid1=-1,int avoid2=-1) const {
        unsigned seen=1,front=1;
        while(front) {
            unsigned next=0,p=front;
            while(p) {
                int i=__builtin_ctz(p);p&=p-1;
                unsigned z=a[i];
                if(i==avoid1) z&=~(1u<<avoid2);
                if(i==avoid2) z&=~(1u<<avoid1);
                next|=z;
            }
            front=next&~seen;seen|=front;
        }
        return seen==(1u<<n)-1;
    }
    vector<pair<int,int>> edges() const {
        vector<pair<int,int>> E;
        for(int i=0;i<n;++i) for(int j=i+1;j<n;++j)
            if((a[i]>>j)&1) E.push_back({i,j});
        return E;
    }
    string g6() const {
        string s(1,char(63+n));
        int b=0,k=0;
        for(int j=1;j<n;++j) for(int i=0;i<j;++i) {
            b=2*b+((a[j]>>i)&1);
            if(++k==6) {s+=char(b+63);b=k=0;}
        }
        if(k) s+=char((b<<(6-k))+63);
        return s;
    }
    vector<H> invariant() {
        for(int v=0;v<n;++v) {
            array<unsigned,16> d{},f{};
            d[v]=1;
            H z=0;
            for(int k=1;k<=9;++k) {
                for(int u=0;u<n;++u) {
                    unsigned p=a[u],s=0;
                    while(p) {int i=__builtin_ctz(p);p&=p-1;s+=d[i];}
                    f[u]=s;
                }
                z=z*1000003+d[v];d.swap(f);
            }
            h[v]=z*1000003+d[v];
        }
        vector<H> key(h.begin(),h.begin()+n);
        sort(key.begin(),key.end());return key;
    }
};
bool iso(const G&A,const G&B,unsigned todo,unsigned used,array<unsigned,16> avail) {
    if(!todo) return true;
    int u=-1,best=20;
    for(unsigned p=todo;p;p&=p-1) {
        int i=__builtin_ctz(p),k=__builtin_popcount(avail[i]&~used);
        if(k==0) return false;
        if(k<best) {best=k;u=i;}
    }
    todo^=1u<<u;
    for(unsigned q=avail[u]&~used;q;q&=q-1) {
        int j=__builtin_ctz(q);
        auto b=avail;
        for(unsigned p=todo;p;p&=p-1) {
            int i=__builtin_ctz(p);
            b[i]&=(A.a[u]&(1u<<i)) ? B.a[j] : ~B.a[j];
        }
        if(iso(A,B,todo,used|(1u<<j),b)) return true;
    }
    return false;
}
int main(int argc,char**argv){
    string dir=argv[1];
    G k;k.n=4;
    for(int i=0;i<4;i++) for(int j=0;j<i;j++) k.edge(i,j);
    vector<G> old{k};
    for(int n=6;n<=16;n+=2) {
        vector<G> cur;
        map<vector<H>,vector<int>> buckets;
        for(const auto&A:old) {
            auto E=A.edges();
            for(size_t i=0;i<E.size();++i) for(size_t j=0;j<i;++j) {
                auto [a,b]=E[i];auto [c,d]=E[j];
                G seed=A;seed.n=n;int x=n-2,y=n-1;
                seed.edge(a,b);seed.edge(c,d);seed.edge(x,y);
                for(auto t: {array<int,4>{a,b,c,d},{a,c,b,d},{a,d,b,c}}) {
                    if(t[0]==t[1]||t[2]==t[3])continue;
                    G g=seed;g.edge(x,t[0]);g.edge(x,t[1]);
                    g.edge(y,t[2]);g.edge(y,t[3]);
                    if(!g.connected())continue;
                    auto &ids=buckets[g.invariant()];bool found=false;
                    for(int id:ids) {
                        auto &h=cur[id];array<unsigned,16> p{};
                        for(int v=0;v<n;++v)for(int z=0;z<n;++z)
                            if(g.h[v]==h.h[z])p[v]|=1u<<z;
                        if(iso(g,h,(1u<<n)-1,0,p)){found=true;break;}
                    }
                    if(!found){ids.push_back(cur.size());cur.push_back(g);}
                }
            }
        }
        ofstream out(dir+"/k"+to_string(n)+".g6");
        int bridgeless=0;
        for(auto &g:cur) {
            bool ok=true;
            for(auto [a,b]:g.edges()) if(!g.connected(a,b)){ok=false;break;}
            if(ok){out<<g.g6()<<'\n';++bridgeless;}
        }
        cout<<"n "<<n<<" connected cubic "<<cur.size()
            <<" bridgeless "<<bridgeless<<endl;
        old.swap(cur);
    }
}
''')
r = subprocess.run(["g++", "-std=c++17", "-O3", str(w/"kernels.cpp"), "-o", str(w/"kernels")],
                   capture_output=True, text=True)
assert r.returncode==0, r.stderr
t=time.monotonic()
subprocess.run([str(w/"kernels"),str(w)], check=True)
print("generation seconds",round(time.monotonic()-t,2),flush=True)

# Screen all choices together by the parity equations for fixed original C,D
# and low subdivision vertices. This is sufficient only; uncovered syndromes
# will still need the unrestricted, selected-distance SAT search.
(w/"screen.py").write_text(r'''
import networkx as nx
def screen(G):
    n=len(G)
    E=sorted(tuple(sorted(e)) for e in G.edges())
    index={e:i for i,e in enumerate(E)}
    tree=nx.bfs_tree(G,0).to_undirected()
    H=[0]*len(E)
    k=0
    for j,(u,v) in enumerate(E):
        if tree.has_edge(u,v): continue
        H[j]=1<<k
        p=nx.shortest_path(tree,u,v)
        for a,b in zip(p,p[1:]):
            H[index[tuple(sorted((a,b)))]] |= 1<<k
        k+=1
    assert k==len(E)-n+1
    adj=[sum(1<<v for v in G[u]) for u in range(n)]
    close={r:[sum(1<<v for v in nx.single_source_shortest_path_length(G,u,cutoff=r))
              for u in range(n)] for r in (2,3)}
    spaces=[(1,)*0 for _ in range(n)]
    for u in range(n):
        hashes=[H[index[tuple(sorted((u,v)))]] for v in G[u]]
        assert hashes[0]^hashes[1]^hashes[2]==0
        spaces[u]=hashes[:2]
    allbits=(1<<n)-1
    def pack(allowed,r,chosen=0):
        yield chosen
        while allowed:
            z=allowed&-allowed;allowed-=z;u=z.bit_length()-1
            yield from pack(allowed&~close[r][u],r,chosen|z)
    unions=set()
    for c in pack(allbits,2):
        ok=allbits&~c
        for u in range(n):
            if c>>u&1:ok&=~adj[u]
        for d in pack(ok,3):
            unions.add(c|d)
    seen=set()
    for b in sorted(unions,key=int.bit_count,reverse=True):
        span={0}
        while b:
            z=b&-b;b-=z
            for h in spaces[z.bit_length()-1]:
                if h not in span:span|={v^h for v in span}
        seen|=span
        if len(seen)==1<<k:break
    return H,sorted(set(range(1<<k))-seen)
''')
sys.path.insert(0,str(w))
import networkx as nx
from collections import Counter
from screen import screen
for n in (14,16):
    lines=(w/f"k{n}.g6").read_bytes().splitlines()
    ix=sorted({i*(len(lines)-1)//63 for i in range(64)})
    t=time.monotonic()
    counts=Counter(len(screen(nx.from_graph6_bytes(lines[i]))[1]) for i in ix)
    print(n,"64-kernel pilot, missing syndromes -> count",sorted(counts.items()),
          "seconds",round(time.monotonic()-t,2),flush=True)
```
