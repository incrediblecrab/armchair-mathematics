```python
import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <memory>
#include <numeric>
#include <random>
#include <tuple>
#include <vector>
using namespace std;
constexpr int L=19,Z=1<<L,M=Z-1,N=9*Z,P=1224392,INF=INT_MAX;
int cut[Z][20];
uint8_t rankz[Z],cat[N],wt[N],rem[N];
using Bounds=array<int,180>;
using Stat=array<int,4>;
inline bool bad(int i,int j){
    int z=i/9,w=j/9,h=0,D=0;
    for(int k=0;k<L;k++){h+=((z>>k)&1)+((w>>k)&1)-1;D=max(D,h);}
    return D<max(i%9/3+j%9/3,i%3+j%3+rankz[z]+rankz[w]-L);
}
inline int cap(int z,int u,int v,int U,int V,int k){
    int d=max(u+U,v+V+rankz[z]+k-L)-1;
    if(d<0||k>L-rankz[z]+d)return -1;
    return cut[(M^z)|cut[z][min(d,(int)rankz[z])]][k];
}
inline int meet(int a,int b){
    int v=0;
    while(a!=b){int p=a&-a,q=b&-b;v|=max(p,q);a^=p;b^=q;}
    return v|a;
}
void restrictTo(Bounds& c,int i,bool init=false){
    int z=i/9,u=i%9/3,v=i%3;
    for(int uv=0;uv<9;uv++)for(int k=0;k<20;k++){
        int& b=c[uv*20+k];
        if(!init&&b<0)continue;
        int t=cap(z,u,v,uv/3,uv%3,k);
        b=init||t<0?t:meet(t,b);
    }
}
vector<int> outs,own,best;
int repair(int i){
    int o=best[i];
    if(o==INF||rem[outs[o]])return o;
    int a=rem[i]?own[i]:INF,z=i/9;
    for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1){
        int j=i+9*(bits&-bits);
        if(best[j]<a)a=min(a,repair(j));
    }
    return best[i]=a;
}
int first(const Bounds& c){
    int a=INF;
    for(int p=0;p<180;p++)if(c[p]>=0){
        int j=9*c[p]+p/20;
        if(best[j]<a)a=min(a,repair(j));
    }
    return a==INF?-1:outs[a];
}
struct Slot{int a,b;vector<int> o;};
vector<Slot> slots;
void initial(){
    vector<int> anchors;
    vector<Stat> down(N),deg(N);
    for(int z=0;z<Z;z++){
        rankz[z]=__builtin_popcount((unsigned)z);unsigned t=z;
        for(int k=0;k<20;k++){cut[z][k]=z^t;t&=t-1;}
    }
    for(int i=0;i<N;i++){
        int z=i/9,u=i%9/3,v=i%3,w=wt[i]=(1+(u==1))*(1+(v==1));
        bool a=2-u+rankz[z&255]>=6&&rankz[z>>9]+v<=5;
        bool b=2-u+rankz[z&1023]>=7&&rankz[z>>11]+v<=4;
        cat[i]=a+2*b;
        if(bad(i,i)){assert(!a&&!b);cat[i]=4;continue;}
        down[i]={a?0:w,a?0:1,w,a?w:0};
        (a?anchors:outs).push_back(i);
        if(!a)rem[i]=w;
    }
    for(int r=0;r<L;r++)for(int z=Z-1;z>=0;--z){
        if(rankz[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1))||(z&(b<<1)))continue;
        for(int uv=0;uv<9;uv++)for(int k=0;k<4;k++)
            down[9*z+uv][k]+=down[9*(z+b)+uv][k];
    }
    for(int i=0;i<N;i++)if(cat[i]<4){
        Bounds c;restrictTo(c,i,true);
        for(int p=0;p<180;p++)if(c[p]>=0)
            for(int k=0;k<4;k++)deg[i][k]+=down[9*c[p]+p/20][k];
    }
    vector<Stat>().swap(down);
    sort(anchors.begin(),anchors.end(),[&](int i,int j){
        return tie(deg[i][0],deg[i][1],i)<tie(deg[j][0],deg[j][1],j);
    });
    sort(outs.begin(),outs.end(),[&](int i,int j){
        return make_tuple(cat[i]!=2,deg[i][cat[i]==2?3:2],i)<
               make_tuple(cat[j]!=2,deg[j][cat[j]==2?3:2],j);
    });
    vector<Stat>().swap(deg);
    own.assign(N,INF);best.resize(N);
    for(int k=0;k<(int)outs.size();k++)own[outs[k]]=k;
    for(int i=N-1;i>=0;i--){
        int z=i/9,a=own[i];
        for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1)
            a=min(a,best[i+9*(bits&-bits)]);
        best[i]=a;
    }
    slots.reserve(P);
    for(int i:anchors){
        Bounds base;restrictTo(base,i,true);int w=wt[i];
        while(w){
            Bounds c=base;int take=w;Slot g{i,-1,{}};
            for(;;){
                int j=first(c);if(j<0)break;
                if(cat[j]==2){assert(g.b<0);g.b=j;}else g.o.push_back(j);
                take=min(take,(int)rem[j]);restrictTo(c,j);
            }
            if(g.b>=0)rem[g.b]-=take;
            for(int j:g.o)rem[j]-=take;
            for(int k=0;k<take;k++)slots.push_back(g);
            w-=take;
        }
    }
    assert(slots.size()==P);
    for(const Slot& g:slots)assert((g.b<0)==(cat[g.a]==3));
    vector<int>().swap(own);vector<int>().swap(best);
}
// One layer indexes all permitted augmentations in a disjoint pool of slots.
// For a given ticket, a cap is eligible iff its one-positions are componentwise
// earlier. A failed path consumes nothing; a successful path fills one gap.
struct Option{int slot,pos;bool dead;};
struct Edge{int option,next;};
struct Bank{
    Bank* below;
    vector<int> head,cache;
    vector<Option> opt;
    vector<Edge> edges;
    vector<uint8_t>& spent;
    array<bool,180> cells;
    long long moves=0;
    Bank(Bank* b,vector<uint8_t>& s,array<bool,180> allowed):
        below(b),head(N,-1),cache(N,-2),spent(s),cells(allowed){}
    void add(int h,int pos,const Bounds& c){
        int id=opt.size();bool some=false;
        for(int p=0;p<180;p++)if(cells[p]&&c[p]>=0){
            int i=9*c[p]+p/20;
            edges.push_back({id,head[i]});head[i]=edges.size()-1;some=true;
        }
        if(some)opt.push_back({h,pos,false});
    }
    void index(int h){
        const Slot& g=slots[h];
        Bounds base;restrictTo(base,g.a,true);if(g.b>=0)restrictTo(base,g.b);
        Bounds all=base;
        for(int j:g.o)restrictTo(all,j);
        add(h,-1,all);
        if(below)for(int q=0;q<(int)g.o.size();q++){
            if(below->lookup(g.o[q])<0)continue;
            Bounds without=base;
            for(int t=0;t<(int)g.o.size();t++)if(t!=q)restrictTo(without,g.o[t]);
            add(h,q,without);
        }
    }
    inline bool live(int o)const{return !opt[o].dead&&!spent[opt[o].slot];}
    int lookup(int i){
        int& v=cache[i];
        if(v==-1||(v>=0&&live(v)))return v;
        int& e=head[i];
        while(e>=0&&!live(edges[e].option))e=edges[e].next;
        if(e>=0)return v=edges[e].option;
        int z=i/9;
        for(int bits=(z&~(z<<1))&~1;bits;bits&=bits-1){
            int j=i-9*((bits&-bits)>>1);
            int k=lookup(j);if(k>=0)return v=k;
        }
        return v=-1;
    }
    bool place(int x){
        for(;;){
            int o=lookup(x);if(o<0)return false;
            Option& v=opt[o];Slot& g=slots[v.slot];
            if(v.pos>=0){
                int y=g.o[v.pos];assert(x!=y||!bad(x,y));
                if(!below->place(y)){v.dead=true;continue;}
                g.o[v.pos]=x;
            }else g.o.push_back(x);
            spent[v.slot]=1;++moves;return true;
        }
    }
};
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    initial();
    vector<int> pend,perm(P);
    for(int i:outs)for(int k=0;k<rem[i];k++)pend.push_back(i);
    printf("starting verified mode-6 layout with %zu pending units\n",pend.size());
    assert(pend.size()==14317);
    mt19937 rng(2320207);
    iota(perm.begin(),perm.end(),0);
    for(int pass=0;!pend.empty()&&sec()<214;pass++){
        int depth=2+min(2,pass/3);
        int per=pass<3?80000:60000;
        shuffle(perm.begin(),perm.end(),rng);
        vector<uint8_t> spent(P);
        vector<unique_ptr<Bank>> layers;
        array<bool,180> all{},wanted{};
        all.fill(true);
        for(int x:pend)wanted[20*(x%9)+rankz[x/9]]=true;
        for(int d=0;d<depth;d++){
            layers.emplace_back(make_unique<Bank>(d?layers[d-1].get():nullptr,spent,
                                                   d==depth-1?wanted:all));
            for(int k=d*per;k<(d+1)*per;k++)layers.back()->index(perm[k]);
        }
        shuffle(pend.begin(),pend.end(),rng);
        vector<int> next;
        for(int x:pend)if(!layers.back()->place(x))next.push_back(x);
        printf("layered pass %d depth %d pool/layer %d gain %zu residual %zu; layer moves",
               pass+1,depth,per,pend.size()-next.size(),next.size());
        for(auto& b:layers)printf(" %lld",b->moves);
        printf("; elapsed %.2f\n",sec());pend.swap(next);
    }
    vector<int> credit(N);
    FILE* f=fopen("cert.bin","wb");assert(f);
    long long checks=0;int maximum=0;
    for(auto& s:slots){
        vector<int> g{s.a};if(s.b>=0)g.push_back(s.b);
        g.insert(g.end(),s.o.begin(),s.o.end());
        int n=g.size();maximum=max(maximum,n);
        assert(fwrite(&n,4,1,f)==1&&fwrite(g.data(),4,n,f)==g.size());
        for(int k=0;k<n;k++){
            assert(++credit[g[k]]<=wt[g[k]]);
            for(int j=0;j<k;j++){assert(bad(g[k],g[j]));++checks;}
        }
    }
    assert(fclose(f)==0);
    fill(rem,rem+N,0);
    for(int x:pend){assert(cat[x]==0);rem[x]++;}
    int np=0;long long mass=0;
    for(int i=0;i<N;i++)if(cat[i]!=4){
        assert(credit[i]+rem[i]==wt[i]);np+=rem[i]>0;mass+=credit[i];
    }
    printf("certificate cost %zu credit %lld direct pair checks %lld max length %d residual weight %zu profiles %d\n",
           slots.size(),mass,checks,maximum,pend.size(),np);
}
'''
with tempfile.TemporaryDirectory(prefix="layer23-",dir=".") as name:
    work=Path(name).resolve()
    (work/"layer.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++17","layer.cpp","-o","layer"],cwd=work,check=True)
    subprocess.run([str(work/"layer")],cwd=work,check=True,timeout=265)
    with (work/"cert.bin").open("rb") as f:
        print("SHA256, little-endian uint32 unit-group length followed by IDs:",
              hashlib.file_digest(f,"sha256").hexdigest())
```
