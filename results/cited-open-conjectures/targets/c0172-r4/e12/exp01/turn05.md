```python
from pathlib import Path
import subprocess, networkx as nx

# Each run starts empty. Generate, classify, and print results in this run.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct G{unsigned char d[18]{},a[18][18]{};};
using Key=array<unsigned,18>;
struct Hash{size_t operator()(const Key& k)const{
    U h=1469598103934665603ull;for(auto x:k)h=(h^x)*1099511628211ull;return h^(h>>32);
}};
Key canon(const G&g,int n){
    int md=*max_element(g.d,g.d+n),best=-1,nr=0;
    struct Root{int u,i,s;}; Root roots[216];
    for(int u=0;u<n;u++)if(g.d[u]==md)for(int i=0;i<md;i++)for(int s:{1,-1}){
        int score=(g.d[g.a[u][i]]*32+g.d[g.a[u][(i+s+md)%md]])*32+g.d[g.a[u][(i-s+md)%md]];
        if(score>best)best=score,nr=0;
        if(score==best)roots[nr++]={u,i,s};
    }
    Key out;out.fill(~0u);
    for(int r=0;r<nr;r++){
        auto [u,first,s]=roots[r];signed char id[18];memset(id,-1,sizeof id);
        int q[18],par[18],tail=1;q[0]=u;id[u]=0;Key code{};bool less=false,ab=false;
        for(int t=0;t<n;t++){
            int v=q[t],d=g.d[v],i=first;
            if(t){i=0;while(g.a[v][i]!=par[t])i++;}
            unsigned m=0;
            for(int j=0;j<d;j++){
                int w=g.a[v][i];if(id[w]<0){q[tail]=w;par[tail]=v;id[w]=tail++;}
                m|=1u<<id[w];i+=s;if(i==d)i=0;else if(i<0)i=d-1;
            }
            code[t]=m;if(!less){if(m>out[t]){ab=true;break;}less=m<out[t];}
        }
        if(!ab)out=code;
    }return out;
}
G split(const G&h,int n,int v,int i,int j){
    G g=h;int d=h.d[v];g.d[v]=g.d[n]=0;
    for(int k=i;k<=j;k++)g.a[v][g.d[v]++]=h.a[v][k];g.a[v][g.d[v]++]=n;
    for(int k=j;;k=(k+1)%d){
        int w=h.a[v][k],p=0;g.a[n][g.d[n]++]=w;while(g.a[w][p]!=v)p++;
        if(k==i||k==j){p+=(k==i);memmove(g.a[w]+p+1,g.a[w]+p,g.d[w]-p);g.a[w][p]=n;g.d[w]++;}
        else g.a[w][p]=n;if(k==i)break;
    }g.a[n][g.d[n]++]=v;return g;
}
int pc(int m){return __builtin_popcount(m);}
int ix(int m){return __builtin_ctz(m);}
struct Data{
    int id[18][18]{},end[48],m=0,N[18]{};
    U inc[18]{},rim[18]{},ban[48]{};
    Data(const G&g,int n){
        for(int v=0;v<n;v++)for(int j=0;j<g.d[v];j++){
            int w=g.a[v][j];N[v]|=1<<w;if(w<v)continue;
            int k=m++;id[v][w]=id[w][v]=k;inc[v]|=1ull<<k;inc[w]|=1ull<<k;end[k]=(1<<v)|(1<<w);
        }
        for(int v=0;v<n;v++)for(int j=0;j<g.d[v];j++){
            int w=g.a[v][j],x=g.a[v][(j+1)%g.d[v]];
            int a=id[v][w],b=id[v][x],c=id[w][x];rim[v]|=1ull<<c;
            if(v<w&&v<x){U f=(1ull<<a)|(1ull<<b)|(1ull<<c);ban[a]|=f;ban[b]|=f;ban[c]|=f;}
        }
    }
    bool cover(int todo,U avail)const{
        if(!todo)return true;U opts=0;int best=100;
        for(int vs=todo;vs;vs&=vs-1){U a=inc[ix(vs)]&avail;int d=__builtin_popcountll(a);
            if(!d)return false;if(d<best){best=d;opts=a;if(d==1)break;}}
        for(int pass=0;pass<2;pass++)for(U s=opts;s;s&=s-1){
            int k=__builtin_ctzll(s);if(((end[k]&todo)!=end[k])!=pass)continue;
            if(cover(todo&~end[k],avail&~ban[k]))return true;
        }return false;
    }
};
struct Proper{
    int adj[18]{},N[18]{},ord[18],bit[18],checks[18][18],nd[18]{},cl[4]{},len;
    Proper(const Data&d,int n,int z){
        int vs=((1<<n)-1)^(1<<z),done=0;len=n-1;
        for(int v=0;v<n;v++)adj[v]=N[v]=d.N[v]&vs;
        for(int v=0;v<n;v++)if(v!=z&&pc(N[v])==3)
            for(int b=N[v];b;b&=b-1){int u=ix(b);adj[u]|=N[v]^(1<<u);}
        for(int i=0;i<len;i++){
            int mx=-1,v=-1;for(int s=vs&~done;s;s&=s-1){
                int w=ix(s),val=64*pc(adj[w]&done)+pc(adj[w]);
                if(val>mx)mx=val,v=w;
            }
            ord[i]=v;bit[i]=1<<v;done|=bit[i];
            for(int s=vs;s;s&=s-1){int w=ix(s);
                if((N[w]&bit[i]) && !(N[w]&~done) && pc(N[w])>3 &&
                   ((d.N[z]>>w&1)||!(pc(N[w])&1)))checks[i][nd[i]++]=N[w];
            }
        }
    }
    bool solve(int i=0,int used=0){
        if(i==len)return true;int b=bit[i],ns=adj[ord[i]];
        for(int c=0;c<min(used+1,4);c++)if(!(cl[c]&ns)){
            cl[c]|=b;bool ok=true;
            for(int j=0;j<nd[i]&&ok;j++){int t=checks[i][j];ok=((cl[0]&t)!=0)+((cl[1]&t)!=0)+((cl[2]&t)!=0)+((cl[3]&t)!=0)>=3;}
            if(ok&&solve(i+1,max(used,c+1)))return true;cl[c]^=b;
        }return false;
    }
};
string g6(const Data&d,int n){
    string s(1,char(63+n));int x=0,k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){
        x=2*x+(d.N[j]>>i&1);if(++k==6)s+=char(63+x),k=x=0;
    }if(k)s+=char(63+(x<<(6-k)));return s;
}
long long cv[19]{},pr[19]{},rest[19][19]{},tot[19]{};
void test(const G&g,int n){
    Data d(g,n);for(int z=0;z<n;z++){
        tot[n]++;U a=((1ull<<d.m)-1)&~(d.inc[z]|d.rim[z]);
        if(d.cover(((1<<n)-1)^(1<<z),a)){cv[n]++;continue;}
        if(Proper(d,n,z).solve()){pr[n]++;continue;}
        int r=g.d[z];if(!rest[n][r])printf("first residual n=%d r=%d g6=%s delete=%d\n",n,r,g6(d,n).c_str(),z);
        rest[n][r]++;
    }
}
int main(){
    setbuf(stdout,nullptr);G seed;for(int v=0;v<6;v++){
        seed.d[v]=4;for(int i=0;i<4;i++){int w;assert(scanf("%d",&w)==1);seed.a[v][i]=w;}
    }
    const int totals[]={1,1,2,4,10,25,87,313,1357,6244,30926,158428,836749};
    vector<G> layer(1,seed);
    for(int n=6;n<18;n++){
        unordered_set<Key,Hash> seen;seen.reserve(totals[n+1-6]+1);vector<G> next;
        if(n<17)next.reserve(totals[n+1-6]);
        auto tic=chrono::steady_clock::now();
        for(auto&h:layer)for(int v=0;v<n;v++)for(int i=0;i<h.d[v];i++)for(int j=i+2;j<h.d[v];j++){
            if(!i&&j==h.d[v]-1)continue;auto g=split(h,n,v,i,j);
            if(seen.emplace(canon(g,n+1)).second){if(n<17)next.push_back(g);if(n>=15)test(g,n+1);}
        }
        swap(layer,next);assert(seen.size()==size_t(totals[n+1-6]));
        int k=n+1;if(k>=16){
            printf("n=%d total=%lld nonrim_cover=%lld proper_after_cover=%lld residual=%lld by_rim:",
                k,tot[k],cv[k],pr[k],tot[k]-cv[k]-pr[k]);
            for(int r=0;r<k;r++)if(rest[k][r])printf(" %d:%lld",r,rest[k][r]);
            printf(" seconds=%.2f\n",chrono::duration<double>(chrono::steady_clock::now()-tic).count());
        }
    }
}
'''
Path("classify.cpp").write_text(src)
subprocess.run(["g++", "-O3", "-march=native", "-std=c++17", "classify.cpp", "-o", "classify"], check=True)
ok, emb = nx.check_planarity(nx.octahedral_graph())
assert ok
rows = " ".join(str(w) for i in range(6) for w in emb.neighbors_cw_order(i))
subprocess.run(["./classify"], input=rows, text=True, check=True)
```
