```python
from pathlib import Path
import tempfile, subprocess, time
from shutil import which

# Keep the offline census and its source together for subsequent runs.
work = Path(tempfile.mkdtemp(prefix="arm23_", dir=Path.cwd()))
print("Workspace:", work, flush=True)
(work/"graphs.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using H=uint64_t;
struct G { unsigned char n=0, a[24][3]{}; };
using E=pair<int,int>;
inline vector<E> edges(const G&g){
    vector<E> r;
    for(int i=0;i<g.n;i++)for(auto j:g.a[i])if(i<j)r.emplace_back(i,j);
    return r;
}
inline int mult(const G&g,int i,int j){
    return (g.a[i][0]==j)+(g.a[i][1]==j)+(g.a[i][2]==j);
}
inline bool digons(const G&g){
    for(int i=0;i<g.n;i++){
        auto a=g.a[i];if(a[0]==a[1]||a[1]==a[2]||a[2]==a[0])return true;
    }return false;
}
inline void repl(G&g,int i,int from,int to){
    for(auto &j:g.a[i])if(j==from){j=to;return;}
    abort();
}
inline void row(G&g,int i,int a,int b,int c){
    g.a[i][0]=a;g.a[i][1]=b;g.a[i][2]=c;
}
inline G dip(G g,E e){
    int p=g.n++,q=g.n++; auto [a,b]=e;
    repl(g,a,b,p);repl(g,b,a,q);row(g,p,a,q,q);row(g,q,b,p,p);return g;
}
inline G tri(G g,int v){
    int p=g.n++,q=g.n++;
    int a=g.a[v][0],b=g.a[v][1],c=g.a[v][2];
    repl(g,b,v,p);repl(g,c,v,q);
    row(g,v,a,p,q);row(g,p,b,v,q);row(g,q,c,v,p);return g;
}
inline G insertpair(G g,E e,E f){
    int p=g.n++,q=g.n++;auto [a,b]=e;auto [c,d]=f;
    repl(g,a,b,p);repl(g,b,a,p);repl(g,c,d,q);repl(g,d,c,q);
    row(g,p,a,b,q);row(g,q,c,d,p);return g;
}
// Invariant for bucketing only. Every deduplication is proved by an isomorphism.
inline H mix(H x){
    x^=x>>29;x*=0x9e3779b97f4a7c15ULL;return x^(x>>31);
}
inline H signature(const G&g,H *h){
    U r[24],s[24],all=(1u<<g.n)-1;
    H z[24];
    for(int i=0;i<g.n;i++){r[i]=1u<<i;h[i]=1;}
    while(true){
        U common=all;
        for(int i=0;i<g.n;i++){
            auto a=g.a[i];s[i]=r[i]|r[a[0]]|r[a[1]]|r[a[2]];
            common &= s[i];h[i]=h[i]*31+__builtin_popcount(s[i]);
        }
        if(common==all)break;
        memcpy(r,s,g.n*sizeof(U));
    }
    for(int k=0;k<4;k++){
        for(int i=0;i<g.n;i++)z[i]=mix(h[i]);
        for(int i=0;i<g.n;i++){auto a=g.a[i];h[i]=3*z[i]+z[a[0]]+z[a[1]]+z[a[2]];}
    }
    H key=0;for(int i=0;i<g.n;i++)key+=mix(h[i]);return key;
}
struct Iso {
    const G &a,&b;
    U pool[24]{},imageNbr[24]{};
    int image[24];
    Iso(const G&x,const G&y,const H *hx,const H *hy):a(x),b(y){
        memset(image,-1,sizeof(image));
        for(int i=0;i<a.n;i++){
            for(int j=0;j<a.n;j++)if(hx[i]==hy[j])pool[i]|=1u<<j;
            for(int j:b.a[i])imageNbr[i]|=1u<<j;
        }
    }
    bool go(U left,U free){
        if(!left)return true;
        int v=-1,best=100;U cand=0;
        for(U m=left;m;m&=m-1){
            int i=__builtin_ctz(m);U p=pool[i]&free;
            for(int j:a.a[i])if(image[j]>=0)p&=imageNbr[image[j]];
            int count=__builtin_popcount(p);if(!count)return false;
            if(count<best){best=count;v=i;cand=p;if(best==1)break;}
        }
        for(;cand;cand&=cand-1){
            int w=__builtin_ctz(cand);bool ok=true;
            for(int j:a.a[v])if(image[j]>=0 && mult(a,v,j)!=mult(b,w,image[j]))ok=false;
            if(!ok)continue;
            image[v]=w;
            if(go(left^(1u<<v),free^(1u<<w)))return true;
            image[v]=-1;
        }
        return false;
    }
};
struct Census{
    vector<G> gs;
    unordered_multimap<H,int> table;
    long long attempts=0;
    void add(const G&g){
        ++attempts;
        H h[24],k[24],key=signature(g,h);
        auto [i,end]=table.equal_range(key);
        for(;i!=end;++i){
            auto &o=gs[i->second];signature(o,k);
            Iso iso(g,o,h,k);U all=(1u<<g.n)-1;
            if(iso.go(all,all))return;
        }
        table.emplace(key,gs.size());gs.push_back(g);
    }
};
inline vector<G> load(string f){
    ifstream in(f,ios::binary|ios::ate);if(!in){cerr<<"missing "<<f<<endl;abort();}
    size_t sz=in.tellg();assert(sz%sizeof(G)==0);vector<G> gs(sz/sizeof(G));
    in.seekg(0);in.read((char*)gs.data(),sz);assert(in);return gs;
}
inline void save(string f,const vector<G>&gs){
    ofstream out(f,ios::binary);out.write((const char*)gs.data(),gs.size()*sizeof(G));assert(out);
}
// Generate exactly the triangle-free simple children of a simple parent,
// possibly with repeats. Both destroyed edges must hit all old triangles.
template<class Callback> inline void pairs(const G&g,const vector<E>&es,Callback cb){
    int n=g.n,m=es.size();int idx[24][24];
    for(int t=0;t<m;t++){auto [a,b]=es[t];idx[a][b]=idx[b][a]=t;}
    H hit[36]{};int nt=0;
    for(auto [a,b]:es)for(int c:g.a[a])if(c>b && mult(g,b,c)){
        H bit=1ULL<<nt++;
        hit[idx[a][b]]|=bit;hit[idx[a][c]]|=bit;hit[idx[b][c]]|=bit;
    }
    if(nt>4)return;
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
        if((hit[i]|hit[j])!=(1ULL<<nt)-1)continue;
        auto [a,b]=es[i];auto [c,d]=es[j];
        if(a!=c && a!=d && b!=c && b!=d)cb(i,j);
    }
}
''')
(work/"gen.cpp").write_text(r'''
#include "graphs.hpp"
int main(int argc,char**argv){
    int begin=atoi(argv[1]),last=atoi(argv[2]);
    if(begin==4){
        G g;g.n=2;row(g,0,1,1,1);row(g,1,0,0,0);save("g2",{g});
    }
    for(int n=begin;n<=last;n+=2){
        auto old=load("g"+to_string(n-2));Census C;
        for(const G&g:old){
            auto es=edges(g);E prev={-1,-1};
            for(auto e:es){
                if(e!=prev)C.add(dip(g,e));prev=e;
            }
            for(int v=0;v<g.n;v++){
                G x=tri(g,v);if(!digons(x))C.add(x);
            }
            if(!digons(g))pairs(g,es,[&](int i,int j){C.add(insertpair(g,es[i],es[j]));});
        }
        long long simple=0;
        for(auto &g:C.gs)simple+=!digons(g);
        save("g"+to_string(n),C.gs);
        cout<<n<<" bridgeless loopless "<<C.gs.size()<<" simple "<<simple
            <<" candidate insertions "<<C.attempts<<endl;
    }
}
''')
# Completeness: contract a double-edge pole, or, if simple, contract a triangle.
# Otherwise a longest path's first vertex has three neighbors on the path;
# the middle-neighbor edge is a chord of a cycle. Deleting that chord preserves
# bridgelessness, and suppressing its ends is simple in a triangle-free graph.
subprocess.run(["g++","-std=c++17","-O3","-march=native","gen.cpp","-o","gen"],
               cwd=work,check=True)
t=time.monotonic()
subprocess.run(["./gen","4","18"],cwd=work,check=True,timeout=265)
print("generation seconds",round(time.monotonic()-t,2),flush=True)
```
