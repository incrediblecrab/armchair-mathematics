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
#include <tuple>
#include <vector>
using namespace std;
constexpr int L=19,Z=1<<L,M=Z-1,N=9*Z,P=1224392,INF=INT_MAX;
int cut[Z][20];
uint8_t rk[Z],cat[N],wt[N],rem[N];
uint16_t ms[N];
using Bounds=array<int,180>;
using Stat=array<int,4>;
inline bool bad(int i,int j){
    int z=i/9,w=j/9,h=0,D=0;
    for(int k=0;k<L;k++){h+=((z>>k)&1)+((w>>k)&1)-1;D=max(D,h);}
    return D<max(i%9/3+j%9/3,i%3+j%3+rk[z]+rk[w]-L);
}
inline int cap(int z,int u,int v,int U,int V,int k){
    int d=max(u+U,v+V+rk[z]+k-L)-1;
    if(d<0||k>L-rk[z]+d)return -1;
    return cut[(M^z)|cut[z][min(d,(int)rk[z])]][k];
}
inline int meet(int a,int b){
    int c=0;
    while(a!=b){int p=a&-a,q=b&-b;c|=max(p,q);a^=p;b^=q;}
    return c|a;
}
void restrictTo(Bounds& c,int i,bool init){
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
struct Slot{int ids[10];int n=0;};
vector<Slot> slots;
void initial(){
    for(int z=0;z<Z;z++){
        rk[z]=__builtin_popcount((unsigned)z);unsigned t=z;
        for(int k=0;k<20;k++){cut[z][k]=z^t;t&=t-1;}
    }
    vector<int> anc;
    vector<Stat> down(N),d(N);
    for(int i=0;i<N;i++){
        int z=i/9,u=i%9/3,v=i%3,w=wt[i]=(1+(u==1))*(1+(v==1));
        for(int k=0;k<10;k++){
            int t=2*k+2;
            if(2-u+rk[z&((1<<(t-2))-1)]>=(t+2)/2 && rk[z>>(t-1)]+v<=(20-t)/2)
                ms[i]|=1<<k;
        }
        bool a=ms[i]&16,b=ms[i]&32;cat[i]=a+2*b;
        if(bad(i,i)){assert(!ms[i]);cat[i]=4;continue;}
        assert(ms[i]);
        down[i]={a?0:w,a?0:1,w,a?w:0};
        (a?anc:outs).push_back(i);
        if(!a)rem[i]=w;
    }
    for(int r=0;r<L;r++)for(int z=Z-1;z>=0;--z){
        if(rk[z]<=r)continue;
        int b=cut[z][r+1]^cut[z][r];
        if(b==(1<<(L-1))||(z&(b<<1)))continue;
        for(int uv=0;uv<9;uv++)for(int k=0;k<4;k++)
            down[9*z+uv][k]+=down[9*(z+b)+uv][k];
    }
    for(int i=0;i<N;i++)if(cat[i]<4){
        Bounds c;restrictTo(c,i,true);
        for(int p=0;p<180;p++)if(c[p]>=0)
            for(int k=0;k<4;k++)d[i][k]+=down[9*c[p]+p/20][k];
    }
    vector<Stat>().swap(down);
    sort(anc.begin(),anc.end(),[&](int i,int j){
        return tie(d[i][0],d[i][1],i)<tie(d[j][0],d[j][1],j);
    });
    sort(outs.begin(),outs.end(),[&](int i,int j){
        return make_tuple(cat[i]!=2,d[i][cat[i]==2?3:2],i)<
               make_tuple(cat[j]!=2,d[j][cat[j]==2?3:2],j);
    });
    vector<Stat>().swap(d);
    own.assign(N,INF);best.resize(N);
    for(int k=0;k<(int)outs.size();k++)own[outs[k]]=k;
    for(int i=N-1;i>=0;i--){
        int z=i/9,a=own[i];
        for(int bits=z&~(z>>1)&(M>>1);bits;bits&=bits-1)
            a=min(a,best[i+9*(bits&-bits)]);
        best[i]=a;
    }
    slots.reserve(P);
    for(int i:anc){
        Bounds base;restrictTo(base,i,true);int w=wt[i];
        while(w){
            Bounds c=base;int take=w;Slot g;g.ids[g.n++]=i;
            for(;;){
                int j=first(c);if(j<0)break;
                assert(g.n<10);g.ids[g.n++]=j;
                take=min(take,(int)rem[j]);restrictTo(c,j,false);
            }
            for(int k=1;k<g.n;k++)rem[g.ids[k]]-=take;
            for(int k=0;k<take;k++)slots.push_back(g);
            w-=take;
        }
    }
    assert(slots.size()==P);
    for(int i:outs)if(cat[i]==2)assert(!rem[i]);
    vector<int>().swap(own);vector<int>().swap(best);
}
struct E{int to,next,cap;};
struct Net{
    static constexpr int S=16,BL=1<<S;
    vector<unique_ptr<E[]>> blocks;
    vector<int> head,lev,it,q;
    int ne=0,rounds=0;
    explicit Net(int n):head(n,-1),lev(n),it(n),q(n){}
    inline E& edge(int e){return blocks[e>>S][e&(BL-1)];}
    int arc(int a,int b,int c){
        int i=ne;
        if(!(i&(BL-1)))blocks.emplace_back(new E[BL]);
        edge(ne++)={b,head[a],c};head[a]=i;
        edge(ne++)={a,head[b],0};head[b]=i+1;
        return i;
    }
    bool bfs(int s,int t){
        fill(lev.begin(),lev.end(),-1);lev[s]=0;q[0]=s;
        int r=1;
        for(int l=0;l<r;l++){
            int a=q[l];
            for(int j=head[a];j>=0;j=edge(j).next){
                auto& e=edge(j);if(!e.cap||lev[e.to]>=0)continue;
                lev[e.to]=lev[a]+1;if(e.to==t)return true;q[r++]=e.to;
            }
        }
        return false;
    }
    int dfs(int a,int t,int lim){
        if(a==t)return lim;
        int f=0;
        for(int& j=it[a];j>=0;j=edge(j).next){
            E& e=edge(j);
            if(!e.cap||lev[e.to]!=lev[a]+1)continue;
            int k=dfs(e.to,t,min(lim-f,e.cap));
            if(k){e.cap-=k;edge(j^1).cap+=k;f+=k;if(f==lim)return f;}
        }
        if(!f)lev[a]=-1;
        return f;
    }
    int flow(int s,int t,int need){
        int val=0;
        while(val<need&&bfs(s,t)){++rounds;it=head;int f=dfs(s,t,need-val);assert(f);val+=f;}
        return val;
    }
};
auto start_=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-start_).count();}
int optimize(int k,int need){
    const int mask=1<<k;
    vector<int> id(N,-1),word;
    for(int i=0;i<N;i++)if(!cat[i]&&(ms[i]&mask)){
        id[i]=word.size();word.push_back(i);
    }
    int n=word.size(),s=n+P,t=s+1;
    Net g(t+1);
    vector<int> se(n,-1),gate(P,-1);
    vector<int8_t> pos(P,-1);
    for(int a=0;a<n;a++){
        int i=word[a],z=i/9;
        if(rem[i])se[a]=g.arc(s,a,rem[i]);
        for(int bits=(z&~(z<<1))&~1;bits;bits&=bits-1){
            int b=id[i-9*((bits&-bits)>>1)];
            if(b>=0)g.arc(a,b,need+1);
        }
    }
    int active=0,holes=0;
    for(int h=0;h<P;h++){
        const Slot& f=slots[h];
        int p=-1;
        for(int j=0;j<f.n;j++)if(ms[f.ids[j]]&mask){assert(p<0);p=j;}
        if(p>=0&&cat[f.ids[p]])continue;
        Bounds c;bool empty=true;
        for(int j=0;j<f.n;j++)if(j!=p){restrictTo(c,f.ids[j],empty);empty=false;}
        assert(!empty);
        bool has=false;
        for(int j=0;j<180;j++)if(c[j]>=0){
            int a=id[9*c[j]+j/20];
            if(a>=0){g.arc(a,n+h,1);has=true;}
        }
        if(!has){assert(p<0);continue;}
        ++active;holes+=p<0;pos[h]=p;
        gate[h]=g.arc(n+h,p<0?t:id[f.ids[p]],1);
    }
    printf("cut %d: tickets %d active slots %d free %d arcs %d need %d built at %.2fs\n",
           2*k+2,n,active,holes,g.ne/2,need,secs());
    int gain=g.flow(s,t,need),changed=0;
    vector<vector<int>> bag(n);
    for(int a=0;a<n;a++)if(se[a]>=0){
        int f=g.edge(se[a]^1).cap;assert(rem[word[a]]>=f);rem[word[a]]-=f;
        while(f--)bag[a].push_back(word[a]);
    }
    for(int h=0;h<P;h++)if(gate[h]>=0&&g.edge(gate[h]^1).cap){
        ++changed;
        if(pos[h]>=0){int i=slots[h].ids[pos[h]];bag[id[i]].push_back(i);}
    }
    for(int a=n-1;a>=0;a--){
        for(int e=g.head[a];e>=0;e=g.edge(e).next)if(!(e&1)){
            int f=g.edge(e^1).cap,b=g.edge(e).to;
            if(!f)continue;
            assert((int)bag[a].size()>=f);
            if(b<n){
                assert(b<a);while(f--){bag[b].push_back(bag[a].back());bag[a].pop_back();}
            }else{
                int h=b-n;assert(f==1&&h<P);Slot& v=slots[h];
                int x=bag[a].back();bag[a].pop_back();
                for(int j=0;j<v.n;j++)if(j!=pos[h])assert(bad(x,v.ids[j]));
                if(pos[h]>=0)v.ids[pos[h]]=x;
                else{assert(v.n<10);v.ids[v.n++]=x;}
            }
        }
        assert(bag[a].empty());
    }
    printf("cut %d gain %d reassignments %d Dinic phases %d at %.2fs\n",
           2*k+2,gain,changed,g.rounds,secs());
    return gain;
}
int main(){
    setvbuf(stdout,nullptr,_IOLBF,0);
    initial();
    int left=0;for(int i:outs)left+=rem[i];
    assert(left==14317);printf("initial pending %d at %.2fs\n",left,secs());
    for(int pass=0;left&&secs()<218;pass++){
        int previous=left;
        array<bool,10> done{};
        while(left&&secs()<218){
            array<int,10> pending{};
            for(int i:outs)if(rem[i])for(int j=0;j<10;j++)
                if(!done[j]&&(ms[i]&(1<<j)))pending[j]+=rem[i];
            int k=max_element(pending.begin(),pending.end())-pending.begin();
            if(!pending[k])break;
            done[k]=true;left-=optimize(k,pending[k]);
        }
        printf("sweep %d remaining %d\n",pass+1,left);
        if(left==previous)break;
    }
    vector<int> credit(N);
    long long pairs=0;int maxlen=0,np=0,verify=0;
    FILE* f=fopen("cert.bin","wb");assert(f);
    for(const Slot& g:slots){
        assert(fwrite(&g.n,4,1,f)==1&&fwrite(g.ids,4,g.n,f)==(unsigned)g.n);
        maxlen=max(maxlen,g.n);int anchorsA=0,anchorsB=0;
        for(int k=0;k<g.n;k++){
            int i=g.ids[k];assert(cat[i]!=4&&++credit[i]<=wt[i]);
            anchorsA+=!!(cat[i]&1);anchorsB+=!!(cat[i]&2);
            for(int j=0;j<k;j++){assert(bad(i,g.ids[j]));pairs++;}
        }
        assert(anchorsA==1&&anchorsB==1);
    }
    assert(fclose(f)==0);
    for(int i=0;i<N;i++)if(cat[i]!=4){
        assert(credit[i]+rem[i]==wt[i]);np+=rem[i]>0;verify+=rem[i];
    }
    assert(verify==left);
    printf("verified cost %zu direct pairs %lld maximum length %d residual weight %d on %d profiles\n",
           slots.size(),pairs,maxlen,left,np);
}
'''
with tempfile.TemporaryDirectory(prefix="cut-flow23-",dir=".") as name:
    work=Path(name).resolve()
    (work/"cutflow.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++17","cutflow.cpp","-o","cutflow"],cwd=work,check=True)
    subprocess.run([str(work/"cutflow")],cwd=work,check=True,timeout=270)
    with (work/"cert.bin").open("rb") as f:
        print("SHA256, unit groups (little-endian uint32 length then IDs):",
              hashlib.file_digest(f,"sha256").hexdigest())
```
