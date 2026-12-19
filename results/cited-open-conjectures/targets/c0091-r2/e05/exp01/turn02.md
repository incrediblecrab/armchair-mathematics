```python
from pathlib import Path
import subprocess, time
W = Path("/tmp/fourport-alihyi_h")
assert (W/"fp.py").exists()
(W/"graphs.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U = uint32_t;
using L = uint64_t;
inline int pc(U x){return __builtin_popcount(x);}
inline int lo(U x){return __builtin_ctz(x);}
struct G{
    int n=0;
    U a[20]{};
    void add(int v,int w){a[v]|=1u<<w;a[w]|=1u<<v;}
    void del(int v,int w){a[v]&=~(1u<<w);a[w]&=~(1u<<v);}
};
inline G decode(const string&s){
    G g; g.n=s[0]-63; int t=0;
    for(int j=1;j<g.n;j++) for(int i=0;i<j;i++,t++)
        if((s[1+t/6]-63)>>(5-t%6)&1)g.add(i,j);
    return g;
}
inline string encode(const G&g,const int *order){
    int n=g.n;
    string s(1+(n*(n-1)/2+5)/6,63);
    s[0]+=n;
    for(int j=1,t=0;j<n;j++)
        for(int i=0;i<j;i++,t++)if(g.a[order[j]]>>order[i]&1)
            s[1+t/6]+=1<<(5-t%6);
    return s;
}
inline vector<pair<int,int>> edges(const G&g){
    vector<pair<int,int>> e;
    for(int i=0;i<g.n;i++)
        for(U m=g.a[i]&~((2u<<i)-1);m;m&=m-1)e.emplace_back(i,lo(m));
    return e;
}
inline L mix64(L x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
// Each signature is invariant under relabelling. Collisions only leave
// a coarser starting partition; never use a hash as the graph's identity.
inline L shellsig(const G&g,int v){
    U reached=1u<<v, layer=reached;
    L h=pc(g.a[v]);
    while(layer){
        U next=0;int inside=0;
        for(U z=layer;z;z&=z-1){
            U a=g.a[lo(z)];next|=a;inside+=pc(a&layer);
        }
        h=h*2053+pc(layer)*64+inside+1;
        layer=next&~reached;reached|=layer;
    }
    return h;
}
inline int rankkeys(int n,const L*k,int*c,int*ord){
    for(int i=0;i<n;i++)ord[i]=i;
    sort(ord,ord+n,[&](int a,int b){return k[a]<k[b];});
    int j=0;c[ord[0]]=0;
    for(int i=1;i<n;i++){j+=k[ord[i]]!=k[ord[i-1]];c[ord[i]]=j;}
    return j+1;
}
inline void branch(const G&g,int*c,int classes,int*ord,string&best){
    int n=g.n;L key[20];
    while(classes<n){
        for(int v=0;v<n;v++){
            // Digits in base four store the multiplicity of each neighbour class.
            L t=0;for(U z=g.a[v];z;z&=z-1)t+=1ULL<<(2*c[lo(z)]);
            key[v]=((L)c[v]<<44)+t;
        }
        int nc=rankkeys(n,key,c,ord);
        if(nc==classes)break;
        classes=nc;
    }
    if(classes==n){
        string s=encode(g,ord);if(best.empty()||s<best)best=s;
        return;
    }
    int cell=-1,bsize=n+1;
    for(int i=0,j;i<n;i=j){
        j=i+1;while(j<n&&c[ord[i]]==c[ord[j]])j++;
        if(j-i>1&&j-i<bsize){bsize=j-i;cell=i;}
    }
    for(int j=cell;j<cell+bsize;j++){
        int v=ord[j];bool twin=false;
        for(int i=cell;i<j;i++){
            int u=ord[i];
            if(!((g.a[u]^g.a[v])&~((1u<<v)|(1u<<u)))){twin=true;break;}
        }
        if(twin)continue;
        int d[20],p[20];copy(c,c+n,d);d[v]=classes;
        // rankkeys in the first refinement supplies p; if already discrete,
        // construct the ordering directly.
        if(classes+1==n)for(int i=0;i<n;i++)p[d[i]]=i;
        branch(g,d,classes+1,p,best);
    }
}
inline string canon(const G&g){
    L k[20];int c[20],o[20];string ans;
    for(int v=0;v<g.n;v++)k[v]=shellsig(g,v);
    int q=rankkeys(g.n,k,c,o);
    branch(g,c,q,o,ans);return ans;
}
inline vector<string> readlines(const string&name){
    vector<string> x;ifstream f(name);string s;
    while(getline(f,s))if(!s.empty())x.push_back(s);
    return x;
}
''')
(W/"census.cpp").write_text(r'''
#include "graphs.hpp"
int main(){
    vector<vector<string>> db(19);
    db[4]={"C~"};
    const int expected[8]={1,2,5,19,85,509,4060,41301};
    for(int n=4;n<=18;n+=2){
        unordered_set<string> bag;
        if(n>4){
            for(const auto&s:db[n-2]){
                G g=decode(s);auto e=edges(g);int u=n-2,v=n-1;
                // Split two distinct edges and join the subdivision vertices.
                for(int i=0;i<(int)e.size();i++)for(int j=0;j<i;j++){
                    auto [a,b]=e[i];auto [c,d]=e[j];G h=g;h.n=n;
                    h.del(a,b);h.del(c,d);h.add(a,u);h.add(b,u);
                    h.add(c,v);h.add(d,v);h.add(u,v);bag.insert(canon(h));
                }
                // Expand a vertex into a triangle.
                for(int a=0;a<g.n;a++){
                    U t=g.a[a];int b=lo(t);t&=t-1;int c=lo(t);G h=g;h.n=n;
                    h.del(a,b);h.del(a,c);h.add(u,b);h.add(v,c);
                    h.add(a,u);h.add(a,v);h.add(u,v);bag.insert(canon(h));
                }
            }
            for(const auto&s:db[n-4]){
                G g=decode(s);
                for(auto [a,b]:edges(g)){
                    G h=g;h.n=n;int i=n-4,j=n-3,k=n-2,l=n-1;
                    h.del(a,b);h.add(a,i);h.add(j,b);h.add(k,l);
                    for(int t:{i,j}){h.add(t,k);h.add(t,l);}
                    bag.insert(canon(h));
                }
            }
            // Join two subdivided cubic graphs by a bridge.
            for(int f=4;2*f<=n-2;f+=2)for(const auto&s:db[f])for(const auto&t:db[n-2-f]){
                G g=decode(s),q=decode(t);
                for(auto [a,b]:edges(g))for(auto [c,d]:edges(q)){
                    G h=g;h.n=n;
                    for(int i=0;i<q.n;i++)h.a[f+i]=q.a[i]<<f;
                    h.del(a,b);h.del(f+c,f+d);
                    h.add(a,n-2);h.add(b,n-2);h.add(f+c,n-1);h.add(f+d,n-1);
                    h.add(n-2,n-1);bag.insert(canon(h));
                }
            }
            db[n].assign(bag.begin(),bag.end());sort(db[n].begin(),db[n].end());
        }
        cout<<"parents "<<n<<": "<<db[n].size()<<" / "<<expected[(n-4)/2]<<endl;
        ofstream out("parents"+to_string(n)+".g6");for(const auto&s:db[n])out<<s<<'\n';
        if(db[n].size()!=size_t(expected[(n-4)/2]))return 2;
    }
}
''')
subprocess.run(["g++","-std=c++17","-O3","-march=native","census.cpp","-o","census"],cwd=W,check=True)
t=time.monotonic()
try:
    p=subprocess.run(["./census"],cwd=W,timeout=269,stdout=subprocess.PIPE,text=True)
    print(p.stdout,"exit",p.returncode,"seconds",round(time.monotonic()-t,2),flush=True)
except subprocess.TimeoutExpired as e:
    print("TIME LIMIT",e.stdout,flush=True)
import networkx as nx
obs=nx.from_graph6_bytes(b"FFqbG")
print("FFqbG neighbourhoods:",[sorted(obs[v]) for v in obs])
```
