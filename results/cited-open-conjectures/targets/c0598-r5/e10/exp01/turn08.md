```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# In the maximum-zero case, S5 symmetry and one surviving state per
# Q-triple leave only four profiles. A winner sees both vacant colors,
# and sees either all or none of the private vertices in each color orbit.
# Test all four without guessing which one survived the previous sweep.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
using H=vector<int>;using W=uint64_t;using R=vector<W>;using C=array<int,3>;
using clockt=chrono::steady_clock;
auto start=clockt::now();
double sec(){return chrono::duration<double>(clockt::now()-start).count();}
int lo(int x){return __builtin_ctz((unsigned)x);}
int pc(int x){return __builtin_popcount((unsigned)x);}
int code(const H&h,int S){int e=0,b=1;while(S){int i=lo(S);S&=S-1;
 for(int z=S;z;z&=z-1,b*=2)if(h[i]&(z&-z))e|=b;}return e;}
int dep(int m,int s){int a=0;for(;s;s&=s-1,m>>=1)if(m&1)a|=s&-s;return a;}
int proj(int m,int s){int a=0,b=1;for(;s;s&=s-1,b*=2)if(m&(s&-s))a|=b;return a;}
H add(H h,int m){int n=h.size();for(int z=m;z;z&=z-1)h[lo(z)]|=1<<n;h.push_back(m);return h;}
int single[1024][32]={},pairban[2][64][16]={};
void init(){array<int,6>x={0,1,2,3,4,5};do{if(x[0]<x[5]){
 H h(6);for(int i=1;i<6;i++){h[x[i]]|=1<<x[i-1];h[x[i-1]]|=1<<x[i];}
 single[code(h,31)][h[5]]=1;pairban[bool(h[4]&32)][code(h,15)][h[4]&15]|=1<<(h[5]&15);
 }}while(next_permutation(x.begin(),x.end()));
 int t=0,a[2]={};for(auto&r:single)for(int x:r)t+=x;
 for(int k:{0,1})for(auto&r:pairban[k])for(int x:r)a[k]+=pc(x);assert(t==360&&a[0]==240&&a[1]==120);}
int prof, nodes,maxn,nlimit;double deadline;
map<string,int> stats;
int mask0(int pair){return pair|(((prof&1?pair:0)|(prof&2?(31^pair):0))<<5);}
int cq(C a){return (1<<a[0])|(1<<a[1])|(1<<a[2]);}
C occup(int pair){C c;int j=0;for(int z=31^pair;z;z&=z-1)c[j++]=lo(z);return c;}
struct Req{C c;int r;};
bool winprofile(const H&h,int m,int pair){
 if((m&1023)!=mask0(pair))return false;
 for(int i=10;i<(int)h.size();i++)if(pc(h[i]&31)==1){
   bool inside=bool(h[i]&pair&31);
   if(bool(m&(1<<i))!=bool(prof&(inside?1:2)))return false;}
 return true;
}
bool allow(const H&h,int m,const vector<Req>&req){
 int q=m&31;if(!q)return false;
 if(pc(q)==1){
   for(int i=5;i<(int)h.size();i++)if(pc(h[i]&31)==1&&(h[i]&31)!=q&&(m&(1<<i)))return false;
   for(auto [c,r]:req){int X=cq(c);if(c[2]<5&&pc(X)==3){
     if(bool(m&(1<<r))!=bool(prof&((q&X)?2:1)))return false;}}
 }
 return true;
}
vector<int> types(const H&h,const vector<int>*base,const vector<Req>&req){
 int n=h.size(),M=1<<n;vector<char>t(M);
 if(base){for(int m:*base)t[m]=t[m+M/2]=1;}else fill(t.begin(),t.end(),1);
 for(int S=1;S<M;S++)if(pc(S)==5&&(!base||(S&M/2))){
 auto&r=single[code(h,S)];int free=(M-1)^S;
 for(int a=0;a<32;a++)if(r[a]){int fix=dep(a,S);for(int z=free;;z=(z-1)&free){t[fix|z]=0;if(!z)break;}}}
 vector<int>u;for(int m=0;m<M;m++)if(t[m]&&allow(h,m,req))u.push_back(m);return u;
}
void put(R&r,int i){r[i/64]|=W(1)<<(i%64);}
bool has(const R&r,int i){return (r[i/64]>>(i%64))&1;}
int sizeR(const R&r){int t=0;for(W x:r)t+=__builtin_popcountll(x);return t;}
vector<int> members(const R&r){vector<int>v;for(int k=0;k<(int)r.size();k++)
 for(W w=r[k];w;w&=w-1)v.push_back(64*k+__builtin_ctzll(w));return v;}
struct Game{
 int n,V,L;H h;vector<int>u;vector<R>N,Co,T,ob;
 vector<C>cc;vector<int>id;vector<vector<int>>dst;
 int ix(C c){return id[(c[0]*n+c[1])*n+c[2]];}
 Game(const H&hh,const vector<int>&uu):n(hh.size()),V(n+uu.size()),L((V+63)/64),h(hh),u(uu),id(n*n*n,-1){
 N.assign(V,R(L));Co.assign(V,R(L));R outside(L);
 for(int i=0;i<n;i++)N[i][0]=h[i]|(1<<i);
 for(int j=n;j<V;j++){put(outside,j);for(int z=u[j-n];z;z&=z-1)put(N[lo(z)],j);}
 for(int j=n;j<V;j++){N[j]=outside;N[j][0]|=u[j-n];Co[j]=outside;}
 // Initially Co is the possible-nonedge relation; then unite with N.
 for(int S=1;S<(1<<n);S++)if(pc(S)==4){
 int e=code(h,S);bool any=false;for(int k:{0,1})for(int a:pairban[k][e])any|=bool(a);if(!any)continue;
 array<vector<int>,16>grp;array<R,16> rs;for(auto&r:rs)r.assign(L,0);
 for(int j=n;j<V;j++){int a=proj(u[j-n],S);grp[a].push_back(j);put(rs[a],j);}
 for(int k:{0,1})for(int a=0;a<16;a++)if(pairban[k][e][a]&&!grp[a].empty()){
 R ban(L);for(int z=pairban[k][e][a];z;z&=z-1)for(int b=0;b<L;b++)ban[b]|=rs[lo(z)][b];
 for(int j:grp[a]){auto&r=k?N[j]:Co[j];for(int b=0;b<L;b++)r[b]&=~ban[b];}}
 }
 for(int j=n;j<V;j++){for(int k=0;k<L;k++)Co[j][k]|=N[j][k];Co[j][0]|=(1<<n)-1;put(Co[j],j);put(N[j],j);}
 // Enforce maximum-zero also on two unnamed vertices of distinct private colors.
 for(int i=n;i<V;i++)if(pc(u[i-n]&31)==1)for(int j=n;j<V;j++)
 if(pc(u[j-n]&31)==1&&(u[i-n]&31)!=(u[j-n]&31))N[i][j/64]&=~(W(1)<<(j%64));
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++){
 C x={a,b,c};id[(a*n+b)*n+c]=cc.size();cc.push_back(x);R v(L);
 for(int k=0;k<L;k++)v[k]=~(N[a][k]|N[b][k]|N[c][k]);
 if(V%64)v.back()&=(W(1)<<(V%64))-1;
 if(c<5&&a<b&&b<c){int pair=31^cq(x);for(int j:members(v)){
 int m=j<n?h[j]:u[j-n];if(!winprofile(h,m,pair))v[j/64]&=~(W(1)<<(j%64));}}
 T.push_back(v);}
 vector<int>mark(cc.size(),-1);
 for(int i=0;i<(int)cc.size();i++){auto[a,b,c]=cc[i];dst.emplace_back();
 for(int x=h[a]|(1<<a);x;x&=x-1)for(int y=h[b]|(1<<b);y;y&=y-1)for(int z=h[c]|(1<<c);z;z&=z-1){
 C d={lo(x),lo(y),lo(z)};sort(d.begin(),d.end());int j=ix(d);
 if(mark[j]!=i){mark[j]=i;dst.back().push_back(j);}}}
 for(int S=1;S<(1<<n);S++)if(pc(S)==4||pc(S)==5){
 int dom=S;bool clique=true;for(int z=S;z;z&=z-1){int i=lo(z);dom|=h[i];clique&=!(S&~(h[i]|1<<i));}
 if(dom!=(1<<n)-1||(pc(S)==5&&clique))continue;
 for(int a=(S-1)&S;a;a=(a-1)&S){if(pc(S)==5&&pc(a)!=2)continue;
 int b=S^a,z=a;for(;z;z&=z-1)if((h[lo(z)]&b)!=b)break;if(z)continue;
 R row(L);for(int j=n;j<V;j++)if(!(u[j-n]&S))put(row,j);ob.push_back(row);break;}}
 }
 bool solve(const vector<Req>&req){
 vector<R>D=T;R enabled(L,~W(0));if(V%64)enabled.back()=(W(1)<<(V%64))-1;
 while(true){
 for(auto [c,r]:req)if(!has(T[ix(c)],r)){stats["lost_req"]++;return false;}
 for(int j=0;j<(int)T.size();j++)if(!sizeR(T[j])){stats["lost_open"]++;return false;}
 vector<const R*> needed;for(auto&r:ob){bool live=false;for(int k=0;k<L;k++)live|=bool(r[k]&enabled[k]);
 if(!live){stats["dom"]++;return false;}needed.push_back(&r);}
 for(auto&r:T)if(!(r[0]&((1<<n)-1)))needed.push_back(&r);
 bool ch=false;
 for(int j=n;j<V;j++)if(has(enabled,j)){for(auto rp:needed){bool y=false;
 for(int k=0;k<L;k++)if(Co[j][k]&(*rp)[k]&enabled[k]){y=true;break;}
 if(!y){enabled[j/64]&=~(W(1)<<(j%64));ch=true;break;}}}
 for(int i=0;i<(int)cc.size();i++){fill(D[i].begin(),D[i].end(),0);
 for(int k=0;k<L;k++)for(W w=T[i][k]&enabled[k];w;w&=w-1){auto&r=N[64*k+__builtin_ctzll(w)];
 for(int b=0;b<L;b++)D[i][b]|=r[b];}}
 for(int i=0;i<(int)cc.size();i++)for(int k=0;k<L;k++){W w=T[i][k]&enabled[k];for(int j:dst[i]){w&=D[j][k];if(!w)break;}
 ch|=w!=T[i][k];T[i][k]=w;}
 if(!ch)return true;
 }}
};
struct Branch{int size=1000000;vector<int>choices;C c;int from;};
vector<int>example;
bool search(H h,vector<int>u,vector<Req>req,int depth){
 // Return true ONLY when all completions close.
 if(sec()>deadline||nodes>=nlimit){stats["cut"]++;return false;}nodes++;
 int n=h.size();maxn=max(n,maxn);
 Game g(h,u);if(!g.solve(req))return true;
 if(depth==0){cout<<"root profile "<<prof<<" types="<<u.size()<<" pair-starts:";
 for(int e=1;e<32;e++)if(pc(e)==2)cout<<" "<<sizeR(g.T[g.ix(occup(e))]);cout<<endl;}
 Branch best;
 // A branch is needed only if no already named vertex could supply it.
 auto consider=[&](R row,C c,int from){
 if(row[0]&((1<<n)-1))return;
 int s=sizeR(row);if(s<best.size)best={s,members(row),c,from};};
 // Prefer the specifically requested B switches when equally narrow.
 for(auto [c,r]:req)for(int e=1;e<32;e++)if(pc(e)==2){
 C d=occup(e);int j=g.ix(d);auto&ds=g.dst[g.ix(c)];
 if(find(ds.begin(),ds.end(),j)==ds.end())continue;
 R row=g.T[j];for(int k=0;k<g.L;k++)row[k]&=g.N[r][k];consider(row,d,r);}
 for(auto [c,r]:req)for(int j:g.dst[g.ix(c)]){
 R row=g.T[j];for(int k=0;k<g.L;k++)row[k]&=g.N[r][k];consider(row,g.cc[j],r);}
 for(int j=0;j<(int)g.cc.size();j++)consider(g.T[j],g.cc[j],-1);
 for(auto&r:g.ob)consider(r,{-1,-1,-1},-2);
 if(best.size==0)return true;
 if(n>=16||best.size>40){stats["cut"]++;if(example.empty())for(int i=10;i<n;i++)example.push_back(h[i]&((1<<i)-1));return false;}
 if(depth<=1)cout<<"profile="<<prof<<" depth="<<depth<<" n="<<n<<" branches="<<best.size<<" target="
 <<best.c[0]<<","<<best.c[1]<<","<<best.c[2]<<" from="<<best.from<<endl;
 for(int j:best.choices){
 int m=u[j-n];auto rr=req;if(best.from!=-2)rr.push_back({best.c,n});H hh=add(h,m);
 if(!search(hh,types(hh,&u,rr),rr,depth+1))return false;}
 return true;
}
int main(){
 init();H h(10);for(int i=0;i<5;i++){h[i]=(31^(1<<i))|1<<(i+5);h[i+5]=1<<i;}
 for(prof=0;prof<4;prof++){deadline=sec()+53;nlimit=1200;nodes=maxn=0;stats.clear();example.clear();
 vector<Req>req;auto u=types(h,nullptr,req);
 int m=mask0(3);assert(find(u.begin(),u.end(),m)!=u.end());
 H hh=add(h,m);req.push_back({occup(3),10});
 bool closed=search(hh,types(hh,&u,req),req,0);
 cout<<"profile "<<prof<<" status="<<(closed?"closed":"unresolved")<<" nodes="<<nodes<<" max-order="<<maxn;
 for(auto[a,b]:stats)cout<<" "<<a<<"="<<b;
 cout<<" example suffix:";for(int m:example)cout<<" "<<m;cout<<" seconds="<<sec()<<endl;}
}
'''
with TemporaryDirectory(prefix="q23_profiles_") as d:
    p=Path(d)/"q.cpp";exe=Path(d)/"q"
    p.write_text(src)
    run([which("g++") or "clang++","-O3","-std=c++17",str(p),"-o",str(exe)],check=True)
    run([str(exe)],check=True)
```
