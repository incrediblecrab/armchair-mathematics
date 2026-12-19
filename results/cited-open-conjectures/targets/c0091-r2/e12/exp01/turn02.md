```python
from pathlib import Path
import subprocess, time
d = next(Path(".").glob("q41theta-*"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t; using H=uint64_t;
struct G { U a[20]{}; };
static int n;
int pc(U b){return __builtin_popcount(b);}
int first(U b){return __builtin_ctz(b);}
void edge(G&g,int x,int y){g.a[x]^=1u<<y;g.a[y]^=1u<<x;}
H mixh(H h){h^=h>>30;h*=0xbf58476d1ce4e5b9ull;h^=h>>27;h*=0x94d049bb133111ebull;return h^(h>>31);}
struct Entry{G g; array<H,20> colors;};
vector<Entry> out;
unordered_map<H,vector<int>> buckets;
bool iso(const G&a,const G&b,U used,U mapped,U cand[]){
    if(pc(mapped)==n)return true;
    int x=-1,best=999;
    for(U t=((1u<<n)-1)^mapped;t;t&=t-1){
        int i=first(t),k=pc(cand[i]&~used);if(!k)return false;
        int score=8*k-pc(a.a[i]&mapped);if(score<best){best=score;x=i;}
    }
    for(U s=cand[x]&~used;s;s&=s-1){
        int y=first(s);U next[20];memcpy(next,cand,n*sizeof(U));
        U done=mapped|(1u<<x);
        for(U t=((1u<<n)-1)^done;t;t&=t-1){
            int i=first(t);next[i]&=((a.a[x]>>i)&1)?b.a[y]:~b.a[y];
        }
        if(iso(a,b,used|(1u<<y),done,next))return true;
    }
    return false;
}
void insertg(const G&g){
    array<H,20> c{}, z{};
    for(int i=0;i<n;++i){
        U layer=1u<<i,seen=layer;H h=1;
        while(layer){
            U next=0;int internal=0;
            for(U t=layer;t;t&=t-1){U a=g.a[first(t)];next|=a;internal+=pc(a&layer);}
            h=h*269+7*pc(layer)+internal;
            layer=next&~seen;seen|=layer;
        }
        c[i]=mixh(h);
    }
    for(int k=0;k<2;k++){
        for(int i=0;i<n;i++){
            H v=0;for(U t=g.a[i];t;t&=t-1)v+=c[first(t)];
            z[i]=mixh(v+17*c[i]);
        }
        swap(c,z);
    }
    H h=0;for(int i=0;i<n;i++)h+=c[i];
    auto &list=buckets[h];
    for(int j:list){
        U cand[20]{};auto &e=out[j];
        for(int i=0;i<n;i++)for(int k=0;k<n;k++)if(c[i]==e.colors[k])cand[i]|=1u<<k;
        if(iso(g,e.g,0,0,cand))return;
    }
    list.push_back(out.size());out.push_back({g,c});
}
string name(int k){return "cubic"+to_string(k)+".bin";}
vector<G> readg(int k){
    vector<G> r;if(k<4)return r;
    FILE*f=fopen(name(k).c_str(),"rb");assert(f);
    G g;while(fread(g.a,4,k,f)==(size_t)k)r.push_back(g);
    fclose(f);return r;
}
void diamond(G&g,int a){edge(g,a,a+2);edge(g,a,a+3);edge(g,a+1,a+2);edge(g,a+1,a+3);edge(g,a+2,a+3);}
int main(int argc,char**argv){
 n=atoi(argv[1]);
 if(n==4){G g;for(int i=0;i<4;i++)for(int j=0;j<i;j++)edge(g,i,j);insertg(g);}
 for(int del:{2,4,6})for(auto &h:readg(n-del)){
    int a=n-del;vector<pair<int,int>> E;
    for(int i=0;i<a;i++)for(U s=h.a[i]&((1u<<i)-1);s;s&=s-1)E.emplace_back(i,first(s));
    if(del==2){
        for(int v=0;v<a;v++){
            U t=h.a[v];int p=first(t);t&=t-1;int q=first(t);
            G g=h;edge(g,v,p);edge(g,v,q);edge(g,p,a);edge(g,q,a+1);
            edge(g,v,a);edge(g,v,a+1);edge(g,a,a+1);insertg(g);
        }
        for(int i=0;i<(int)E.size();i++)for(int j=0;j<i;j++){
            auto [p,q]=E[i];auto [r,s]=E[j];G g=h;edge(g,p,q);edge(g,r,s);
            edge(g,p,a);edge(g,q,a);edge(g,r,a+1);edge(g,s,a+1);edge(g,a,a+1);insertg(g);
        }
    }else for(auto [p,q]:E){
        G g=h;edge(g,p,q);diamond(g,a);
        if(del==4){edge(g,p,a);edge(g,q,a+1);}
        else{edge(g,a,a+4);edge(g,a+1,a+4);edge(g,a+4,a+5);edge(g,a+5,p);edge(g,a+5,q);}
        insertg(g);
    }
 }
 FILE*f=fopen(name(n).c_str(),"wb");assert(f);
 for(auto &e:out)assert(fwrite(e.g.a,4,n,f)==(size_t)n);
 fclose(f);printf("%d %zu\n",n,out.size());
}
'''
(d/"generate.cc").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-march=native","generate.cc","-o","generate"],cwd=d,check=True)
for n,count in zip(range(4,19,2),(1,2,5,19,85,509,4060,41301)):
    t=time.monotonic()
    p=subprocess.run(["./generate",str(n)],cwd=d,capture_output=True,text=True,check=True,timeout=185)
    print(p.stdout.strip(), "seconds",round(time.monotonic()-t,2),flush=True)
    assert int(p.stdout.split()[1])==count
```
