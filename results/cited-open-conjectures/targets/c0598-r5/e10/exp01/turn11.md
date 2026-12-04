```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which

# Replay the four-vertex prerequisite without importing any of its
# eliminations. Before branching, name each possible exterior type in
# turn and project losing states back. A failed lookahead excludes that
# type only in the current branch, with its current required winners.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using H=vector<int>;using C=array<int,3>;using R=vector<uint64_t>;using U=uint64_t;
struct Req{C c;int r;};
int one[1024][32]={},two[64][16]={},canon[64];
set<int> known; map<string,int> stat;
auto beginT=chrono::steady_clock::now();
double now(){return chrono::duration<double>(chrono::steady_clock::now()-beginT).count();}
double stopT;
int lo(int x){return __builtin_ctz((unsigned)x);}
int pc(int x){return __builtin_popcount((unsigned)x);}
void put(R&r,int i){r[i/64]|=U(1)<<(i%64);}
void del(R&r,int i){r[i/64]&=~(U(1)<<(i%64));}
bool has(const R&r,int i){return (r[i/64]>>(i%64))&1;}
int sz(const R&r){int t=0;for(U w:r)t+=__builtin_popcountll(w);return t;}
vector<int> members(const R&r){vector<int> v;for(int k=0;k<(int)r.size();k++)
 for(U w=r[k];w;w&=w-1)v.push_back(64*k+__builtin_ctzll(w));return v;}
void edge(H&h,int i,int j){h[i]|=1<<j;h[j]|=1<<i;}
int code(const H&h,int S){int e=0,b=1;while(S){int i=lo(S);S&=S-1;
 for(int z=S;z;z&=z-1,b*=2)if(h[i]&(z&-z))e|=b;}return e;}
int dep(int m,int s){int a=0;for(;s;s&=s-1,m>>=1)if(m&1)a|=s&-s;return a;}
int proj(int m,int s){int a=0,b=1;for(;s;s&=s-1,b*=2)if(m&(s&-s))a|=b;return a;}
int rel(int e,array<int,4> g){
 H h(4);int b=1;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,b*=2)if(e&b)edge(h,g[i],g[j]);
 return code(h,15);}
void init(){
 array<int,6>x={0,1,2,3,4,5};
 do{if(x[0]<x[5]){
 H h(6);for(int j=1;j<6;j++)edge(h,x[j-1],x[j]);
 one[code(h,31)][h[5]]=1;if(h[4]&32)two[code(h,15)][h[4]&15]|=1<<(h[5]&15);
 }}while(next_permutation(x.begin(),x.end()));
 int n=0,m=0;for(auto&r:one)for(int a:r)n+=a;for(auto&r:two)for(int a:r)m+=pc(a);assert(n==360&&m==120);
 for(int e=0;e<64;e++){array<int,4>g={0,1,2,3};canon[e]=e;
 do{canon[e]=min(canon[e],rel(e,g));}while(next_permutation(g.begin(),g.end()));}}
bool path6(const H&h,int i,int f,int d){
 if(d==6)return true;
 for(int z=f&h[i];z;z&=z-1)if(path6(h,lo(z),f&~h[i]&~(1<<i),d+1))return true;
 return false;}
bool good(const H&h){for(int i=0;i<(int)h.size();i++)if(path6(h,i,((1<<h.size())-1)^(1<<i),1))return false;return true;}
H seed(int a,int b){
 H h(8);for(int i=0;i<4;i++)edge(h,i,i+4);
 int t=1;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,t*=2){if(a&t)edge(h,i,j);if(b&t)edge(h,i+4,j+4);}return h;}
H add(H h,int m){int n=h.size();h.push_back(0);for(int z=m;z;z&=z-1)edge(h,n,lo(z));return h;}
vector<int> types(const H&h,const vector<int>*base=nullptr){
 int n=h.size(),M=1<<n;vector<char>t(M);
 if(base){for(int m:*base)t[m]=t[m+M/2]=1;}else for(int m=0;m<M;m++)t[m]=bool(m&15);
 for(int S=1;S<M;S++)if(pc(S)==5&&(!base||(S&M/2))){
 auto&r=one[code(h,S)];int free=(M-1)^S;
 for(int a=0;a<32;a++)if(r[a]){int fix=dep(a,S);for(int z=free;;z=(z-1)&free){t[fix|z]=0;if(!z)break;}}}
 vector<int>v;for(int m=0;m<M;m++)if(t[m])v.push_back(m);return v;}
struct Game{
 int n,V,L;H h;vector<int>u,id,typeid;vector<C>cc;vector<R>N,T,ob;
 vector<vector<int>>dst;R enabled;
 int ix(C c)const{return id[(c[0]*n+c[1])*n+c[2]];}
 Game(const H&hh,const vector<int>&uu,const Game*par=nullptr):
 n(hh.size()),V(n+uu.size()),L((V+63)/64),h(hh),u(uu),id(n*n*n,-1),typeid(1<<n,-1),enabled(L,~U(0)){
 if(V%64)enabled.back()=(U(1)<<(V%64))-1;
 N.assign(V,R(L));R outside(L);
 for(int i=0;i<n;i++)N[i][0]=h[i]|(1<<i);
 for(int j=n;j<V;j++){int m=u[j-n];typeid[m]=j;put(outside,j);for(int z=m;z;z&=z-1)put(N[lo(z)],j);}
 for(int j=n;j<V;j++){N[j]=outside;N[j][0]|=u[j-n];}
 for(int S=1;S<(1<<n);S++)if(pc(S)==4){
 int e=code(h,S);
 if(known.count(canon[e])){
 int d=S;for(int z=S;z;z&=z-1)d|=h[lo(z)];
 if(d==(1<<n)-1){ob.emplace_back(L);for(int j=n;j<V;j++)if(!(u[j-n]&S))put(ob.back(),j);}}
 bool any=false;for(int x:two[e])any|=bool(x);if(!any)continue;
 array<vector<int>,16>grp;array<R,16> rs;for(auto&r:rs)r.assign(L,0);
 for(int j=n;j<V;j++){int a=proj(u[j-n],S);grp[a].push_back(j);put(rs[a],j);}
 for(int a=0;a<16;a++)if(!grp[a].empty()&&two[e][a]){
 R ban(L);for(int z=two[e][a];z;z&=z-1)for(int k=0;k<L;k++)ban[k]|=rs[lo(z)][k];
 for(int j:grp[a])for(int k=0;k<L;k++)N[j][k]&=~ban[k];}}
 vector<int>mp(V);
 if(par){assert(par->n==n-1);int mask=(1<<(n-1))-1;
 for(int j=0;j<V;j++){mp[j]=j<n-1?j:par->typeid[(j==n-1?h[n-1]:u[j-n])&mask];assert(mp[j]>=0);}}
 for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++){
 C x={a,b,c};id[(a*n+b)*n+c]=cc.size();cc.push_back(x);R v(L);
 for(int k=0;k<L;k++)v[k]=enabled[k]&~(N[a][k]|N[b][k]|N[c][k]);
 if(par&&c<n-1){auto&r=par->T[par->ix(x)];for(int j:members(v))if(!has(r,mp[j]))del(v,j);}
 T.push_back(move(v));}
 vector<int>mk(cc.size(),-1);
 for(int i=0;i<(int)cc.size();i++){auto[a,b,c]=cc[i];dst.emplace_back();
 for(int x=h[a]|(1<<a);x;x&=x-1)for(int y=h[b]|(1<<b);y;y&=y-1)for(int z=h[c]|(1<<c);z;z&=z-1){
 C d={lo(x),lo(y),lo(z)};sort(d.begin(),d.end());int j=ix(d);
 if(mk[j]!=i){mk[j]=i;dst.back().push_back(j);}}}}
 vector<int> pool(){vector<int>v;for(int j=n;j<V;j++)if(has(enabled,j))v.push_back(u[j-n]);return v;}
 bool solve(const vector<Req>&req){
 for(auto&r:ob){bool any=false;for(int k=0;k<L;k++)any|=bool(r[k]&enabled[k]);if(!any)return false;}
 for(auto&r:T)for(int k=0;k<L;k++)r[k]&=enabled[k];vector<R>D=T;
 while(true){
 for(auto [c,r]:req)if(!has(T[ix(c)],r))return false;
 for(int i=0;i<(int)cc.size();i++){
 if(!sz(T[i]))return false;fill(D[i].begin(),D[i].end(),0);
 for(int k=0;k<L;k++)for(U w=T[i][k];w;w&=w-1){auto&r=N[64*k+__builtin_ctzll(w)];
 for(int z=0;z<L;z++)D[i][z]|=r[z];}}
 bool ch=false;
 for(int i=0;i<(int)cc.size();i++)for(int k=0;k<L;k++){U w=T[i][k];for(int d:dst[i]){w&=D[d][k];if(!w)break;}
 ch|=w!=T[i][k];T[i][k]=w;}
 if(!ch)return true;}}
};
bool look(Game&g,const vector<Req>&req){
 for(int sweep=0;sweep<4;sweep++){
 auto pool=g.pool();bool change=false;
 for(int m:pool){
 if(now()>stopT)return true;
 int j=g.typeid[m];H next=add(g.h,m);auto v=types(next,&pool);Game f(next,v,&g);
 stat["lookaheads"]++;
 if(!f.solve(req)){del(g.enabled,j);change=true;stat["excluded_types"]++;}
 else for(int i=0;i<(int)g.cc.size();i++)if(has(g.T[i],j)&&!has(f.T[f.ix(g.cc[i])],g.n)){
 del(g.T[i],j);change=true;}
 if(change&&!g.solve(req))return false;
 }
 if(!change)break;
 }
 return true;
}
bool prove(Game&g,vector<Req>req,int depth){
 if(!g.solve(req)){stat["direct_leaf"]++;return true;}
 if(now()>stopT||depth>=10||g.n>=13){stat["cutoff"]++;return false;}
 if(!look(g,req)){stat["lookahead_leaf"]++;return true;}
 if(now()>stopT){stat["cutoff"]++;return false;}
 vector<R> have(g.cc.size(),R(g.L));for(auto [c,r]:req)put(have[g.ix(c)],r);
 int best=1000000,which=-2;R row;
 auto consider=[&](R rr,int j){
 for(int k=0;k<g.L;k++){if(j>=0&&(rr[k]&have[j][k]))return;rr[k]&=g.enabled[k];}
 int named=__builtin_popcountll(rr[0]&((1<<g.n)-1));
 int cost=sz(rr)*4+(named?1:0);if(cost<best){best=cost;which=j;row=move(rr);}};
 for(auto [c,r]:req)for(int d:g.dst[g.ix(c)]){R x=g.T[d];for(int k=0;k<g.L;k++)x[k]&=g.N[r][k];consider(move(x),d);}
 for(auto&r:g.ob)consider(r,-1);for(int i=0;i<(int)g.cc.size();i++)consider(g.T[i],i);
 if(which==-2||sz(row)>24){stat["cutoff"]++;return false;}
 stat["branches"]++;auto pool=g.pool();for(int j:members(row)){
 auto r2=req;if(which>=0)r2.push_back({g.cc[which],min(j,g.n)});
 if(j<g.n){Game child=g;if(!prove(child,r2,depth+1))return false;}
 else {H next=add(g.h,g.u[j-g.n]);auto v=types(next,&pool);Game child(next,v,&g);
 if(!prove(child,r2,depth+1))return false;}}
 return true;
}
int main(){
 init();int total=0,passed=0;
 for(auto[a,v]:vector<pair<int,int>>{{15,0},{63,0},{7,1},{31,0},{30,0}}){
 bool success=true;
 for(int p=0;p<64;p++){H h=seed(a,p);if(pc(h[4+v]>>4)!=3||!good(h))continue;
 int b=p;array<int,4>g={0,1,2,3};do{if(g[v]==v&&rel(a,g)==a)b=min(b,rel(p,g));}while(next_permutation(g.begin(),g.end()));
 if(p!=b)continue;total++;
 vector<Req> req;for(int i=0;i<4;i++){C c;int t=0;for(int j=0;j<4;j++)if(i!=j)c[t++]=j;req.push_back({c,4+i});}
 auto u=types(h);for(int m=0;m<256;m++)assert(binary_search(u.begin(),u.end(),m)==(bool(m&15)&&good(add(h,m))));
 Game root(h,u);stat.clear();stopT=min(235.,now()+8.5);bool closed=prove(root,req,0);success&=closed;passed+=closed;
 cout<<"core="<<a<<" vacancy="<<v<<" private="<<p<<" "<<(closed?"closed":"unresolved");
 for(auto [key,num]:stat)cout<<" "<<key<<"="<<num;cout<<endl;}
 if(success)known.insert(a);}
 cout<<"verified "<<passed<<"/"<<total<<" rooted cases; independently closed shapes";
 for(int a:known)cout<<" "<<a;cout<<"; seconds="<<now()<<endl;
}
'''
with TemporaryDirectory(prefix="q23_prereq_") as d:
    p=Path(d)/"verify.cpp";exe=Path(d)/"verify"
    p.write_text(cpp)
    run([which("g++") or "clang++","-std=c++17","-O3",str(p),"-o",str(exe)],check=True)
    run([str(exe)],check=True)
```
