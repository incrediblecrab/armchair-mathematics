```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Self-contained: no files from earlier runs are needed.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t; using B=uint64_t; using N=int64_t;
int pc(U x){return __builtin_popcount(x);}
int pop(U&x){int i=__builtin_ctz(x);x&=x-1;return i;}
int popB(B&x){int i=__builtin_ctzll(x);x&=x-1;return i;}

struct Gap{int h,p,q;};
using Rule=vector<Gap>;
N D[9][61],G[9][61][9];
vector<Rule> rules[9][61];
bool built[9][61];
N disk(int,int);
N gaps(int r,int p,int q){
    if(!p||!q)return !r&&!p&&!q;
    N&v=G[r][p][q];if(v>=0)return v;
    v=gaps(r,p-1,q-1);
    for(int h=1;h<=r;h++)for(int a=1;a<=p;a++)for(int b=1;b<=q;b++)
        if(N m=disk(h,a+b))v+=m*gaps(r-h,p-a,q-b);
    return v;
}
N disk(int r,int d){
    if(r<1||d<4||d>7*r+2||(r-d)%2||(d%2&&d<9))return 0;
    N&v=D[r][d];if(v<0)v=gaps(r-1,d-1,8);return v;
}
void make(vector<Rule>&rs,Rule&w,int r,int p,int q){
    if(!p||!q){if(!p&&!q&&!r)rs.push_back(w);return;}
    if(gaps(r,p-1,q-1)){
        w.push_back({0,1,1});make(rs,w,r,p-1,q-1);w.pop_back();
    }
    for(int h=1;h<=r;h++)for(int a=1;a<=p;a++)for(int b=1;b<=q;b++)
        if(disk(h,a+b)&&gaps(r-h,p-a,q-b)){
            w.push_back({h,a,b});make(rs,w,r-h,p-a,q-b);w.pop_back();
        }
}
auto& getrules(int r,int d){
    if(!built[r][d]){Rule w;make(rules[r][d],w,r-1,d-1,8);built[r][d]=true;}
    return rules[r][d];
}
struct Graph{
    U e[31]={};int n=4;
    void add(int u,int v){e[u]|=U(1)<<v;e[v]|=U(1)<<u;}
    U step(U x)const{U s=0;while(x)s|=e[pop(x)];return s;}
    bool bad(int x,int y,int q)const{
        if(q==1&&(e[x]>>y&1))return true;
        int t=7-q;if(t<0)return false;
        U a=U(1)<<x,b=U(1)<<y;
        for(int i=0;i<t/2;i++)a=step(a);
        for(int i=0;i<(t+1)/2;i++)b=step(b);
        return (a&b)!=0;
    }
};
struct Hole{int r,d;unsigned char v[32];};
struct Jobs{Hole h[8];int n;};

// Each relation is a four-bit mask of allowed endpoint overlap sizes.
// Test the integral seven-column slice of the endpoint LP first: a yes
// here is already an exact feasible LP certificate, not a relaxation.
int triple[35],idx[128],ov[35][35],comp[16][16];
B allow[16][35];bool star[16][16][16];
void tables(){
    int n=0;for(int x=0;x<128;x++)if(pc(x)==3){triple[n]=x;idx[x]=n++;}
    for(int i=0;i<35;i++)for(int j=0;j<35;j++){
        int o=pc(triple[i]&triple[j]);ov[i][j]=1<<o;
        for(int r=0;r<16;r++)if(r>>o&1)allow[r][i]|=B(1)<<j;
    }
    for(int r=0;r<16;r++)for(int s=0;s<16;s++)for(int j=0;j<35;j++)
        if(allow[r][0]&allow[s][j])comp[r][s]|=ov[0][j];
    for(int r=0;r<16;r++)for(int s=0;s<16;s++)
        for(int i=0;i<35;i++)for(int j=0;j<35;j++)
            if(bool(allow[r][i]&allow[s][j])!=bool(comp[r][s]&ov[i][j]))abort();
    for(int r=1;r<15;r++)for(int s=1;s<15;s++)for(int t=1;t<15;t++){
        bool ok=true;
        for(int j=0;j<35&&ok;j++)for(int k=0;k<35&&ok;k++)
            if((comp[r][s]&ov[0][j])&&(comp[r][t]&ov[0][k])&&
               (comp[s][t]&ov[j][k])&&!(allow[r][0]&allow[s][j]&allow[t][k]))ok=false;
        star[r][s][t]=ok;
    }
}
constexpr int lengthrel[]={8,1,12,3,14,7,15};
constexpr B ALL=(B(1)<<35)-1;
struct Kernel{
    U adj[18]={},live=0;unsigned char R[18][18];bool good=true;
    void put(int u,int v,int r){
        if(u==v){good&=bool(r&8);return;}
        if(adj[u]>>v&1)r&=R[u][v];
        if(!r){good=false;return;}
        if(r==15)return;
        adj[u]|=U(1)<<v;adj[v]|=U(1)<<u;R[u][v]=R[v][u]=r;
    }
    void setup(const Graph&g){
        U ends=15;int id[31],n=0;
        for(int v=4;v<g.n;v++)if(pc(g.e[v])!=2)ends|=U(1)<<v;
        for(U z=ends;z;){int u=pop(z);id[u]=n++;}
        if(n>18)abort();live=(U(1)<<n)-1;
        for(U z=ends;z;){
            int u=pop(z);
            for(U x=g.e[u];x;){
                int v=pop(x),p=u,l=1;
                while(!(ends>>v&1)){
                    int w=__builtin_ctz(g.e[v]^(U(1)<<p));p=v;v=w;++l;
                }
                if(u==v)abort();
                if(u<v)put(id[u],id[v],lengthrel[min(6,l)]);
            }
        }
    }
    void reduce(){
        while(good){
            int u=-1,best=4;
            for(U x=live&~U(15);x;){
                int v=pop(x),d=pc(adj[v]);if(d>=best)continue;
                if(d==3){
                    U y=adj[v];int a=pop(y),b=pop(y),c=pop(y);
                    if(!star[R[v][a]][R[v][b]][R[v][c]])continue;
                }
                best=d;u=v;if(d<=1)break;
            }
            if(u<0)return;
            for(U x=adj[u];x;){
                int v=pop(x);adj[v]^=U(1)<<u;
                for(U y=x;y;){int w=pop(y);put(v,w,comp[R[u][v]][R[u][w]]);}
            }
            live^=U(1)<<u;
        }
    }
    bool solve(U un,const array<B,18>&d)const{
        if(!un)return true;
        int u=-1,best=36,tie=-1;
        for(U x=un;x;){
            int v=pop(x),s=__builtin_popcountll(d[v]),h=pc(adj[v]&un);
            if(s<best||(s==best&&h>tie)){u=v;best=s;tie=h;}
        }
        un^=U(1)<<u;
        for(B x=d[u];x;){
            int c=popB(x);auto a=d;bool ok=true;
            for(U y=adj[u]&un;y;){
                int v=pop(y);a[v]&=allow[R[u][v]][c];if(!a[v]){ok=false;break;}
            }
            if(ok&&solve(un,a))return true;
        }
        return false;
    }
    bool check(int law)const{
        int rim[]={idx[7],idx[56],idx[law==1?67:7],idx[law==2?88:56]};
        array<B,18>d;d.fill(ALL);
        for(int u=0;u<4;u++)for(U x=adj[u];x;){
            int v=pop(x);
            if(v<4){if(!(R[u][v]&ov[rim[u]][rim[v]]))return false;}
            else{d[v]&=allow[R[u][v]][rim[u]];if(!d[v])return false;}
        }
        return solve(live&~U(15),d);
    }
};
bool oriented(const Graph&g){
    // Use only rim-invariant data; retain all ties, and test all three
    // aligned laws on every retained rooted disk.
    int d[4],h[4]={};for(int i=0;i<4;i++)d[i]=pc(g.e[i]);
    unsigned ties=0;
    for(int k=1;k<8;k++){
        int f=k<4?1:-1,p=k%4,j=0;
        for(;j<4;j++){int t=d[(p+f*j+8)%4]-d[j];if(t<0)return false;if(t>0)break;}
        if(j==4)ties|=1u<<k;
    }
    if(!ties)return true;
    for(int i=0;i<4;i++)for(U x=g.e[i]&~U(15);x;){
        int v=pop(x),q=pc(g.e[v]);h[i]+=q*q;
    }
    while(ties){
        int k=pop(ties),f=k<4?1:-1,p=k%4;
        for(int j=0;j<4;j++){int t=h[(p+f*j+8)%4]-h[j];if(t<0)return false;if(t>0)break;}
    }
    return true;
}
N accepted,tested,fail[3],hist[15],byroot;int target,root;
bool stopped=false;
auto start=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void finish(const Graph&g){
    if(g.n!=(7*target+6)/2)abort();
    ++accepted;++byroot;
    if((byroot%262144)==0 && secs()>245){stopped=true;return;}
    if(!oriented(g))return;
    ++tested;Kernel k;k.setup(g);k.reduce();hist[pc(k.live)-4]++;
    for(int l=0;l<3;l++)if(!k.good||!k.check(l)){
        if(fail[l]++==0){
            cout<<"integral failure r="<<target<<" root="<<root<<" rank="<<byroot<<" law="<<l<<" edges=";
            for(int u=0;u<g.n;u++)for(U x=g.e[u];x;){int v=pop(x);if(u<v)cout<<u<<":"<<v<<" ";}
            cout<<endl;
        }
    }
}
void search(const Graph&g,const Jobs&j,bool first=false){
    if(stopped)return;
    if(!j.n){finish(g);return;}
    const Hole&z=j.h[j.n-1];
    if(z.r==1){Jobs a=j;--a.n;search(g,a);return;}
    auto&rs=getrules(z.r,z.d);
    int end=first?root+1:(int)rs.size();
    for(int k=first?root:0;k<end&&!stopped;k++){
        Graph f=g;Jobs a=j;--a.n;int pos=1;bool ok=true;
        for(auto t:rs[k]){
            if(!t.h){++pos;continue;}
            int x=z.v[pos%z.d],y=z.v[(pos+t.p)%z.d];
            if(f.bad(x,y,t.q)){ok=false;break;}
            int base=f.n,last=x;
            for(int i=1;i<t.q;i++){if(f.n>=31)abort();f.add(last,f.n);last=f.n++;}
            f.add(last,y);
            if(t.h>1){
                Hole&b=a.h[a.n++];b.r=t.h;b.d=t.p+t.q;
                for(int i=0;i<=t.p;i++)b.v[i]=z.v[(pos+i)%z.d];
                for(int i=1;i<t.q;i++)b.v[t.p+i]=base+t.q-1-i;
            }
            pos+=t.p;
        }
        if(ok)search(f,a);
    }
}
int main(){
    memset(D,-1,sizeof D);memset(G,-1,sizeof G);tables();
    for(int r:{4,6,8}){
        target=r;tested=accepted=0;memset(hist,0,sizeof hist);memset(fail,0,sizeof fail);
        Graph g;for(int i=0;i<4;i++)g.add(i,(i+1)%4);
        Jobs j{};j.n=1;j.h[0].r=r;j.h[0].d=4;
        for(int i=0;i<4;i++)j.h[0].v[i]=i;
        for(root=0;root<(int)getrules(r,4).size()&&!stopped;root++){
            byroot=0;search(g,j,true);
            cout<<"r="<<r<<" root="<<root<<" complete="<<!stopped<<" accepted_here="<<byroot
                <<" cumulative_tested="<<tested<<" seconds="<<secs()<<endl;
        }
        cout<<"r="<<r<<" complete="<<!stopped<<" accepted="<<accepted<<" tested="<<tested
            <<" integral_failures="<<fail[0]<<","<<fail[1]<<","<<fail[2]<<" interior_kernel_sizes=";
        for(int h=0;h<15;h++)if(hist[h])cout<<h<<":"<<hist[h]<<" ";
        cout<<endl;
        if(!stopped && accepted!=(r==4?297:r==6?121726:75110530))abort();
    }
}
'''
with TemporaryDirectory(prefix="disk8_") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(p/"run.cpp"),"-o",str(p/"run")],check=True)
    subprocess.run([str(p/"run")],check=True,timeout=265)
```
