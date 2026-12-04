```python
from pathlib import Path
import subprocess
import networkx as nx

# Joint search shortcut. Let U be the vertices incident to neither a marked
# face nor a selected ear. For any triangle carrying a selected ear on uv,
# it suffices to make the old triangle uvw rainbow: color the ear tip with
# the missing color. Then u,v both pass, irrespective of all other tips.
# For the Boolean interval L <= U <= A, one certificate therefore suffices:
#   - three old neighbor colors at every vertex of A;
#   - rainbow every face disjoint from L, and the old face of each rim edge
#     disjoint from L. This covers ALL ear subsets/markings in the interval.
# Failure of this shortcut is NOT a counterexample.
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
    int id[18][18]{},end[48],m=0,N[18]{},face[32],nf=0;
    U inc[18]{},rim[18]{},ban[48]{};
    Data(const G&g,int n){
        for(int v=0;v<n;v++)for(int j=0;j<g.d[v];j++){
            int w=g.a[v][j];N[v]|=1<<w;if(w<v)continue;
            int k=m++;id[v][w]=id[w][v]=k;inc[v]|=1ull<<k;inc[w]|=1ull<<k;end[k]=(1<<v)|(1<<w);
        }
        for(int v=0;v<n;v++)for(int j=0;j<g.d[v];j++){
            int w=g.a[v][j],x=g.a[v][(j+1)%g.d[v]];
            int a=id[v][w],b=id[v][x],c=id[w][x];rim[v]|=1ull<<c;
            if(v<w&&v<x){U f=(1ull<<a)|(1ull<<b)|(1ull<<c);ban[a]|=f;ban[b]|=f;ban[c]|=f;
                face[nf++]=(1<<v)|(1<<w)|(1<<x);}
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
    string g6(int n)const{
        string s(1,char(63+n));int x=0,k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            x=2*x+(N[j]>>i&1);if(++k==6)s+=char(63+x),k=x=0;
        }if(k)s+=char(63+(x<<(6-k)));return s;
    }
};
struct Disk{
    int vs,n,z,N[18]{},key[32],tri[32],nt=0;
    Disk(const Data&d,int k,int h):vs(((1<<k)-1)^(1<<h)),n(k),z(h){
        for(int v=0;v<n;v++)N[v]=d.N[v]&vs;
        for(int j=0;j<d.nf;j++){
            int t=d.face[j];if(t>>z&1)continue;
            // A 4-connected parent's link is induced: two rim vertices of
            // this triangle form a rim edge. For a boundary face, requiring
            // rainbow when the edge misses L subsumes when the face misses L.
            int e=t&d.N[z];assert(pc(e)<=2);
            key[nt]=(pc(e)==2?e:t);tri[nt++]=t;
        }
    }
};
void clique(int* adj,int t){for(int s=t;s;s&=s-1){int v=ix(s);adj[v]|=t^(1<<v);}}
struct Solver{
    const Disk&d;int adj[18]{},seq[18],check[18][18],nd[18]{},cl[4]{};
    Solver(const Disk&disk,int L,int must):d(disk){
        for(int j=0;j<d.nt;j++)if(!(d.key[j]&L))clique(adj,d.tri[j]);
        int larger=0;for(int s=must;s;s&=s-1){int v=ix(s);assert(pc(d.N[v])>=3);
            if(pc(d.N[v])==3)clique(adj,d.N[v]);else larger|=1<<v;}
        int done=0;
        for(int i=0;i<d.n-1;i++){
            int v=-1,best=-1;for(int s=d.vs&~done;s;s&=s-1){
                int w=ix(s),val=64*pc(adj[w]&done)+pc(adj[w]);
                if(val>best)best=val,v=w;
            }seq[i]=v;done|=1<<v;
            for(int s=larger;s;s&=s-1){int w=ix(s);if(!(d.N[w]&~done)){
                check[i][nd[i]++]=d.N[w];larger^=1<<w;
            }}
        }
    }
    bool pass(int t)const{return (!!(cl[0]&t))+(!!(cl[1]&t))+(!!(cl[2]&t))+(!!(cl[3]&t))>=3;}
    bool solve(int i=0,int used=0){
        if(i==d.n-1)return true;int v=seq[i],b=1<<v;
        for(int c=0;c<min(used+1,4);c++)if(!(adj[v]&cl[c])){
            cl[c]|=b;bool ok=true;for(int j=0;j<nd[i]&&ok;j++)ok=pass(check[i][j]);
            if(ok&&solve(i+1,max(used,c+1)))return true;cl[c]^=b;
        }return false;
    }
    void verify(int L,int must)const{
        assert((cl[0]|cl[1]|cl[2]|cl[3])==d.vs);
        for(int j=0;j<d.nt;j++)if(!(d.key[j]&L))assert(pass(d.tri[j]));
        for(int s=must;s;s&=s-1)assert(pass(d.N[ix(s)]));
    }
};
long long nodes[19]{},total[19]{},covers[19]{},proper[19]{},res[19]{},fail[19]{},maxnodes[19]{};
int badL;
bool intervals(const Disk&d,int L,int A,bool root){
    nodes[d.n]++;Solver all(d,L,A);
    if(all.solve()){all.verify(L,A);if(root)proper[d.n]++;return true;}
    if(root)res[d.n]++;
    Solver pt(d,L,L);if(!pt.solve()){badL=L;return false;}pt.verify(L,L);
    int f=0;for(int s=A&~L;s;s&=s-1){int w=ix(s);if(!pt.pass(d.N[w]))f|=1<<w;}
    assert(f);
    // pt handles all U in this interval avoiding f. Partition the rest
    // according to the first failed vertex they include.
    while(f){int b=f&-f;if(!intervals(d,L|b,A,false))return false;A^=b;f^=b;}
    return true;
}
void test(const G&g,int n){
    Data d(g,n);for(int z=0;z<n;z++){
        total[n]++;U a=((1ull<<d.m)-1)&~(d.inc[z]|d.rim[z]);
        if(d.cover(((1<<n)-1)^(1<<z),a)){covers[n]++;continue;}
        Disk h(d,n,z);auto pre=nodes[n];
        if(!intervals(h,0,h.vs,true)){
            if(fail[n]<10)printf("shortcut gap n=%d parent=%s delete=%d U=%x rim=%d\n",
                n,d.g6(n).c_str(),z,badL,g.d[z]);
            fail[n]++;
        }maxnodes[n]=max(maxnodes[n],nodes[n]-pre);
    }
}
int main(){
    setbuf(stdout,nullptr);G seed;for(int v=0;v<6;v++){
        seed.d[v]=4;for(int i=0;i<4;i++){int w;assert(scanf("%d",&w)==1);seed.a[v][i]=w;}
    }
    const int totals[]={1,1,2,4,10,25,87,313,1357,6244,30926,158428,836749};
    vector<G> layer(1,seed);auto tic=chrono::steady_clock::now();
    for(int n=6;n<18;n++){
        unordered_set<Key,Hash> seen;seen.reserve(totals[n+1-6]+1);vector<G> next;
        if(n<17)next.reserve(totals[n+1-6]);
        for(auto&h:layer)for(int v=0;v<n;v++)for(int i=0;i<h.d[v];i++)for(int j=i+2;j<h.d[v];j++){
            if(!i&&j==h.d[v]-1)continue;auto g=split(h,n,v,i,j);
            if(seen.emplace(canon(g,n+1)).second){
                if(n<17)next.push_back(g);if(n>=15)test(g,n+1);
                if(n==17 && seen.size()%100000==0)printf("order18 parents=%zu gaps_so_far=%lld elapsed=%.1f\n",
                    seen.size(),fail[18],chrono::duration<double>(chrono::steady_clock::now()-tic).count());
            }
        }
        swap(layer,next);assert(seen.size()==size_t(totals[n+1-6]));
        int k=n+1;if(k>=16)printf("n=%d total=%lld nonrim_cover=%lld proper_after_cover=%lld residual=%lld residual_certified=%lld shortcut_gaps=%lld interval_nodes=%lld max_nodes_per_core=%lld elapsed=%.2f\n",
            k,total[k],covers[k],proper[k],res[k],res[k]-fail[k],fail[k],nodes[k],maxnodes[k],
            chrono::duration<double>(chrono::steady_clock::now()-tic).count());
    }
}
'''
Path("joint.cpp").write_text(src)
subprocess.run(["g++", "-O3", "-march=native", "-std=c++17", "joint.cpp", "-o", "joint"], check=True)
ok, emb = nx.check_planarity(nx.octahedral_graph())
assert ok
rows = " ".join(str(w) for i in range(6) for w in emb.neighbors_cw_order(i))
subprocess.run(["./joint"], input=rows, text=True, check=True)
```
