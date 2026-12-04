```python
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
using M=uint16_t;
using G=array<M,10>;
using A=array<U,16>;
using T=array<int,3>;
constexpr int L=220;
int id[10][10][10], nc[11], mask[L], K, W, H, up[L], downp[L];
vector<T> ts;
A col[10], miss[L];
vector<array<int,5>> ss;
vector<int> last5[10];
vector<array<int,2>> ij;
A ban[252][1024];
struct Goal {int c,r,h;};
vector<Goal> goals;
bool bit(const A& a,int m){return (a[m>>6]>>(m&63))&1;}
void put(A& a,int m){a[m>>6]|=U(1)<<(m&63);}
void init(){
    for(int k=0;k<10;k++){
        for(int j=0;j<=k;j++)for(int i=0;i<=j;i++){
            int d=ts.size(); T p={i,j,k}; ts.push_back(p);
            do{id[p[0]][p[1]][p[2]]=d;}while(next_permutation(p.begin(),p.end()));
            mask[d]=(1<<i)|(1<<j)|(1<<k);
        }
        nc[k+1]=ts.size();
    }
    for(int m=0;m<1024;m++){
        for(int i=0;i<10;i++)if(m&(1<<i))put(col[i],m);
        for(int d=0;d<L;d++)if(!(m&mask[d]))put(miss[d],m);
    }
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)ij.push_back({i,j});
    for(int t=4;t<10;t++)for(int a=0;a<t;a++)for(int b=a+1;b<t;b++)
    for(int c=b+1;c<t;c++)for(int d=c+1;d<t;d++){
        last5[t].push_back(ss.size()); ss.push_back({a,b,c,d,t});
    }
    array<int,6> p={0,1,2,3,4,5};
    do{
        if(p[0]>p[5])continue;
        int ed[6]={};
        for(int i=1;i<6;i++)ed[p[i]]|=1<<p[i-1],ed[p[i-1]]|=1<<p[i];
        int key=0;
        for(int i=0;i<10;i++)key|=((ed[ij[i][0]]>>ij[i][1])&1)<<i;
        for(int s=0;s<(int)ss.size();s++)for(int j=0;j<16;j++){
            U z=~U(0);
            for(int i=0;i<5;i++)z&=(ed[5]&(1<<i))?col[ss[s][i]][j]:~col[ss[s][i]][j];
            ban[s][key][j]|=z;
        }
    }while(next_permutation(p.begin(),p.end()));
}
int key(const G&g,int s){
    int k=0;auto v=ss[s];
    for(int i=0;i<10;i++)k|=((g[v[ij[i][0]]]>>v[ij[i][1]])&1)<<i;
    return k;
}
A full(const G&g,int n){
    int nw=1<<(n-6);A a{};fill_n(a.begin(),nw,~U(0));
    for(int t=4;t<n;t++)for(int s:last5[t]){
        auto &f=ban[s][key(g,s)];
        for(int j=0;j<nw;j++)a[j]&=~f[j];
    }
    return a;
}
A extend(const G&g,int n,const A&old){
    A a{};int w=1<<(n-7);
    for(int j=0;j<w;j++)a[j+w]=a[j]=old[j];
    for(int s:last5[n-1]){
        auto &f=ban[s][key(g,s)];
        for(int j=0;j<2*w;j++)a[j]&=~f[j];
    }
    return a;
}
G append(G g,int n,int m){
    g[n]=m;for(int i=0;i<n;i++)if(m>>i&1)g[i]|=1<<n;return g;
}
struct Board{
    int n,a,b,e,N,nw; bool alive=true;
    A all,ext{}; G cl;
    vector<M> safe,w,z,off;
    vector<uint8_t> mv;
    Board(G g,int n,A legal,int a=-1,int b=-1,int e=-1):
        n(n),a(a),b(b),e(e),N(nc[n]),nw(1<<(n-6)),all(legal),cl(g),
        safe(N),w(N),z(N),off(N+1){
        for(int i=0;i<n;i++)cl[i]|=1<<i;
        int hit[L]={};
        for(int c=0;c<N;c++){
            off[c]=mv.size();auto [x,y,t]=ts[c];
            safe[c]=((1<<n)-1)&~(cl[x]|cl[y]|cl[t]);
            if(!safe[c])continue;
            for(int p=cl[x];p;p&=p-1)for(int q=cl[y];q;q&=q-1)for(int r=cl[t];r;r&=r-1){
                int d=id[__builtin_ctz(p)][__builtin_ctz(q)][__builtin_ctz(r)];
                if(hit[d]!=c+1){hit[d]=c+1;mv.push_back(d);}
            }
        }
        assert(mv.size()<65536);off[N]=mv.size();
    }
};
vector<Board> bs;
int one[256],two[256][256][2];
U s0[L][4],s1[256][L][8];
bool exists(int i){return i>=0&&bs[i].alive;}
void domain(Board&B){
    B.ext={};
    for(int j=0;j<B.nw;j++)for(U w=B.all[j];w;w&=w-1){
        int m=64*j+__builtin_ctzll(w), p=m&((1<<K)-1);
        if(!exists(one[p]))continue;
        if(B.n>K&&!exists(two[B.a][p][(m>>K)&1]))continue;
        if(B.n>K+1&&!exists(two[B.b][p][m>>(K+1)]))continue;
        put(B.ext,m);
    }
}
void support(){
    for(auto &x:s0)x[0]=x[1]=x[2]=x[3]=0;
    for(int a=0;a<(1<<K);a++)if(exists(one[a]))
        for(int d=0;d<nc[K+1];d++)fill_n(s1[a][d],2*W,U(0));
    for(auto &B:bs)if(B.alive){
        if(B.n==K+1){
            for(int d=0;d<nc[K];d++)if(B.w[d]&(1<<K))
                s0[d][B.a>>6]|=U(1)<<(B.a&63);
        }else if(B.n==K+2){
            int m=B.b+(B.e<<K),p=B.a+(B.e<<K);
            for(int d=0;d<nc[K+1];d++){
                if(B.w[d]&(2<<K))s1[B.a][d][m>>6]|=U(1)<<(m&63);
                if(B.w[up[d]]&(1<<K))s1[B.b][d][p>>6]|=U(1)<<(p&63);
            }
        }
    }
}
void step(Board&B){
    M ready[L], nb[1024]={};
    for(int i=0;i<B.n;i++)for(int m=0;m<(1<<i);m++)nb[m+(1<<i)]=nb[m]|B.cl[i];
    for(int d=0;d<B.N;d++){
        int hi=0;U lo=0;
        for(int j=0;j<B.nw;j++){
            U u=B.ext[j]&miss[d][j];
            if(!(mask[d]&(3<<K)))u&=s0[d][j&(W-1)];
            if(B.n>K && !(mask[d]&(2<<K)))u&=s1[B.a][d][j&(2*W-1)];
            if(B.n>K+1 && !(mask[d]&(1<<K)))u&=s1[B.b][downp[d]][(j&(W-1))|((j>>1)&W)];
            if(u){hi|=64*j;lo|=u;}
        }
        for(int i=0;i<6;i++)if(lo&col[i][0])hi|=1<<i;
        ready[d]=nb[B.w[d]]|hi;
    }
    for(int c=0;c<B.N;c++){
        int v=B.w[c];for(int j=B.off[c];v&&j<B.off[c+1];j++)v&=ready[B.mv[j]];
        B.z[c]=v;
    }
}
bool holds(const Board&B,int j){
    for(auto o:goals)if(o.h>=j&&!(B.w[o.c]&(1<<o.r)))return false;
    return true;
}
bool check(G g,int k,int depth){
    K=k;H=depth;W=1<<(K-6);bs.clear();
    for(auto &a:two)for(auto &b:a)b[0]=b[1]=-1;
    fill_n(one,256,-1);
    for(int d=0;d<nc[K+2];d++){
        auto [i,j,t]=ts[d];
        auto f=[&](int x){return x==K?K+1:x;};auto h=[&](int x){return x==K+1?K:x;};
        up[d]=id[f(i)][f(j)][f(t)];downp[d]=id[h(i)][h(j)][h(t)];
    }
    A base=full(g,K);bs.emplace_back(g,K,base);
    for(int a=0;a<(1<<K);a++)if(bit(base,a)){
        G h=append(g,K,a);one[a]=bs.size();bs.emplace_back(h,K+1,extend(h,K+1,base),a);
    }
    for(int a=0;a<(1<<K);a++)if(one[a]>=0){
        G h=append(g,K,a);A child=bs[one[a]].all;
        for(int b=a;b<(1<<K);b++)for(int e=0;e<2;e++){
            int m=b+(e<<K);if(!bit(child,m))continue;
            assert(one[b]>=0);G f=append(h,K+1,m);two[a][b][e]=two[b][a][e]=bs.size();
            bs.emplace_back(f,K+2,extend(f,K+2,child),a,b,e);
        }
    }
    printf(" boards %zu",bs.size());fflush(stdout);
    for(int it=1;;it++){
        int del=0;
        for(auto &B:bs)if(B.alive&&B.n==K+2&&(!exists(one[B.a])||!exists(one[B.b]))){B.alive=false;del++;}
        for(auto &B:bs)if(B.alive){domain(B);B.w=B.safe;}
        for(int j=1;j<=H;j++){
            support();for(auto &B:bs)if(B.alive)step(B);
            for(auto &B:bs)if(B.alive){
                B.w.swap(B.z);
                if(!holds(B,j)){B.alive=false;del++;}
            }
            if(!bs[0].alive){
                printf(" EXCLUDED(pass=%d,level=%d)\n",it,j);fflush(stdout);return true;
            }
        }
        printf(" -%d",del);fflush(stdout);
        if(!del){puts(" unresolved");fflush(stdout);return false;}
    }
}
int main(){
    init();G cyc{};for(int i=0;i<6;i++)cyc[i]=(1<<((i+1)%6))|(1<<((i+5)%6));
    int c1=id[1][2][3],c2=id[0][1][3];
    for(auto [t,h]:vector<pair<int,int>>{{52,5},{36,11}}){
        G g=append(cyc,6,t);goals={{c1,5,h},{c2,6,h}};
        printf("first %d depth %d",t,h);
        if(check(g,7,h))continue;
        // Branch on the tightest simultaneous move requiring a fresh vertex.
        // Its actual witness must survive h-1 and remains distinguished.
        Board B(g,7,full(g,7));vector<int> best;int dest=-1;
        for(auto o:goals)for(int j=B.off[o.c];j<B.off[o.c+1];j++){
            int d=B.mv[j];if(B.safe[d]&B.cl[o.r])continue;
            vector<int> opts;
            for(int m=0;m<128;m++)if(bit(B.all,m)&&(m&(1<<o.r))&&!(m&mask[d])
                &&exists(one[m])&&(bs[one[m]].w[d]&128))opts.push_back(m);
            // At a fixed point w is W_h; we need W_{h-1}. Do not use
            // W_h to prune these candidates: recompute using presence only.
            opts.clear();
            for(int m=0;m<128;m++)if(bit(B.all,m)&&(m&(1<<o.r))&&!(m&mask[d])&&exists(one[m]))opts.push_back(m);
            if(dest<0||opts.size()<best.size()){dest=d;best=opts;}
        }
        assert(dest>=0);auto [a,b,c]=ts[dest];
        printf("required move to (%d,%d,%d); witness masks:",a,b,c);
        for(int m:best)printf(" %d",m);puts("");fflush(stdout);
        int failed=0;
        goals.push_back({dest,7,h-1});
        for(int m:best){
            printf("  first %d, required witness %d",t,m);fflush(stdout);
            failed+=check(append(g,7,m),8,h);
        }
        printf("  excluded %d of %zu branches\n",failed,best.size());fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d) / "audit")
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    "-x", "c++", "-", "-o", exe], input=src, text=True, check=True)
    subprocess.run([exe], check=True)
```
