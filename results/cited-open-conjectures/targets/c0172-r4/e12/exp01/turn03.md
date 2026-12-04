```python
from pathlib import Path
import networkx as nx
import subprocess

# Generate the deletion parents locally; no external catalogue is assumed.
# Each record stores the clockwise neighbor lists, so rim order is retained.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unordered_set>
using namespace std;
constexpr int MAXN=18;
struct Plane {
    uint8_t d[MAXN]{}, a[MAXN][MAXN]{};
    bool read(FILE* f,int n){
        if(fread(d,1,n,f)!=size_t(n)){assert(feof(f));return false;}
        for(int i=0;i<n;i++)if(fread(a[i],1,d[i],f)!=d[i])abort();
        return true;
    }
    void write(FILE* f,int n)const{
        fwrite(d,1,n,f);
        for(int i=0;i<n;i++)fwrite(a[i],1,d[i],f);
    }
};
using Key=array<uint32_t,MAXN>;
struct Hash {
    size_t operator()(const Key& k)const {
        uint64_t h=1469598103934665603ull;
        for(auto x:k)h=(h^x)*1099511628211ull;
        return h^(h>>32);
    }
};
// A directed root edge and a rotation direction determine a BFS labeling.
// Keep every root attaining the maximal local degree tuple before canonizing.
Key canonical(const Plane& g,int n){
    int md=*max_element(g.d,g.d+n), best=-1,nr=0;
    struct Root{uint8_t u,i;int8_t s;}; Root roots[6*MAXN*2];
    for(int u=0;u<n;u++)if(g.d[u]==md){
        int d=g.d[u];
        for(int i=0;i<d;i++)for(int s:{1,-1}){
            int j=i+s;if(j==d)j=0;else if(j<0)j=d-1;
            int k=i-s;if(k==d)k=0;else if(k<0)k=d-1;
            int score=(g.d[g.a[u][i]]*32+g.d[g.a[u][j]])*32+g.d[g.a[u][k]];
            if(score>best)best=score,nr=0;
            if(score==best)roots[nr++]={(uint8_t)u,(uint8_t)i,(int8_t)s};
        }
    }
    Key out;out.fill(UINT32_MAX);
    for(int r=0;r<nr;r++){
        auto [u,first,s]=roots[r];
        int8_t id[MAXN];memset(id,-1,sizeof(id));
        uint8_t q[MAXN],parent[MAXN];q[0]=u;id[u]=0;
        int tail=1;Key code{};bool smaller=false,discard=false;
        for(int t=0;t<n;t++){
            int v=q[t],d=g.d[v],i=first;
            if(t){i=0;while(g.a[v][i]!=parent[t])i++;}
            uint32_t mask=0;
            for(int j=0;j<d;j++){
                int w=g.a[v][i];
                if(id[w]<0){q[tail]=w;parent[tail]=v;id[w]=tail++;}
                mask|=1u<<id[w];
                i+=s;if(i==d)i=0;else if(i<0)i=d-1;
            }
            code[t]=mask;
            if(!smaller){
                if(mask>out[t]){discard=true;break;}
                smaller=mask<out[t];
            }
        }
        if(!discard)out=code;
    }
    return out;
}
void insert_at(Plane& g,int v,int at,int y){
    memmove(g.a[v]+at+1,g.a[v]+at,g.d[v]-at);g.a[v][at]=y;g.d[v]++;
}
Plane split(const Plane& h,int n,int v,int i,int j){
    Plane g=h;
    int a=h.a[v][i],b=h.a[v][j],d=h.d[v];
    g.d[v]=0;g.d[n]=0;
    for(int k=i;k<=j;k++)g.a[v][g.d[v]++]=h.a[v][k];
    g.a[v][g.d[v]++]=n;
    for(int k=j;;k=(k+1)%d){
        int w=h.a[v][k];g.a[n][g.d[n]++]=w;
        int p=0;while(g.a[w][p]!=v)p++;
        if(w==a)insert_at(g,w,p+1,n);
        else if(w==b)insert_at(g,w,p,n);
        else g.a[w][p]=n;
        if(k==i)break;
    }
    g.a[n][g.d[n]++]=v;return g;
}
int main(int argc,char**argv){
    int n=atoi(argv[1]);assert(n>=6&&n<MAXN);
    char file[64];sprintf(file,"parents%d.bin",n);FILE* in=fopen(file,"rb");assert(in);
    sprintf(file,"parents%d.tmp",n+1);FILE* out=fopen(file,"wb");assert(out);
    unordered_set<Key,Hash> seen;
    const int totals[]={1,1,2,4,10,25,87,313,1357,6244,30926,158428,836749};
    seen.reserve(totals[n+1-6]+10);
    Plane h;long long splits=0,parents=0;
    auto tic=chrono::steady_clock::now();
    while(h.read(in,n)){
        parents++;
        for(int v=0;v<n;v++){
            int d=h.d[v];
            for(int i=0;i<d;i++)for(int j=i+2;j<d;j++){
                if(i==0 && j==d-1)continue;
                Plane g=split(h,n,v,i,j);splits++;
                if(seen.emplace(canonical(g,n+1)).second)g.write(out,n+1);
            }
        }
    }
    fclose(in);fclose(out);
    printf("order=%d parents_in=%lld splits=%lld distinct=%zu seconds=%.2f\n",n+1,parents,splits,seen.size(),
           chrono::duration<double>(chrono::steady_clock::now()-tic).count());
    // The target orders have independent totals in the research log.
    if(n+1>=16 && seen.size()!=size_t(totals[n+1-6]))return 2;
    char dest[64];sprintf(dest,"parents%d.bin",n+1);return rename(file,dest)!=0;
}
'''
Path("parents.cpp").write_text(src)
subprocess.run(["g++", "-O3", "-std=c++17", "parents.cpp", "-o", "parents"], check=True)
g = nx.octahedral_graph()
ok, emb = nx.check_planarity(g)
assert ok
rows = [bytes(emb.neighbors_cw_order(i)) for i in range(6)]
Path("parents6.bin").write_bytes(bytes(map(len, rows)) + b"".join(rows))
for n in range(6, 17):
    subprocess.run(["./parents", str(n)], check=True)
```
