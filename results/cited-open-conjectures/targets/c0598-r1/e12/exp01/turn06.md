```python
import pathlib, shutil, subprocess, tempfile

# Continue only the 174 type-limit cutoffs. Compute compatibility rows
# on demand, in natural neighborhood-mask order, not a |U|^2 matrix.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <tuple>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;
using B=uint64_t; using V=vector<int>; using G=V; using C=array<int,5>;
struct State {C c;int r;}; using W=vector<State>;
struct M {int i,s;C d;};
struct D {M m;V v;};
int ix(int x){return __builtin_ctz((unsigned)x);}
int wt(int x){return __builtin_popcount((unsigned)x);}
double tim(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
double end1,globalEnd; int nodes,peak,ord,leaves,jointLeaves,nrows;
string reason;
void budget(){if(tim()>end1){reason="time";throw 1;}}
int ex(int x,int s){
#if defined(__BMI2__)
return _pext_u32(x,s);
#else
int a=0,i=0;for(;s;s&=s-1,++i)if(x&(s&-s))a|=1<<i;return a;
#endif
}
int dep(int x,int s){
#if defined(__BMI2__)
return _pdep_u32(x,s);
#else
int a=0;for(;s;s&=s-1,x>>=1)if(x&1)a|=s&-s;return a;
#endif
}
int code(const G&g,int s){int q=0,t=0,k=0;for(;s;s&=s-1){int b=s&-s;q|=ex(g[ix(b)],t)<<(k*(k-1)/2);t|=b;++k;}return q;}
int nextset(int s){int b=s&-s,v=s+b;return v+(((v^s)/b)>>2);}
G seed(int m){G g(12);auto edge=[&](int a,int b){g[a]|=1<<b;g[b]|=1<<a;};
for(int i=0;i<6;i++)edge(i,i+1);for(int i=0;i<5;i++){edge(i,7+i);edge(6,7+i);}
int h=0;for(int i=7;i<12;i++)for(int j=i+1;j<12;j++)if(m&(1<<h++))edge(i,j);return g;}
W init(){W w{{{0,1,2,3,4},6}};for(int i=0;i<5;i++){C c{};int j=0;for(int v=0;v<6;v++)if(v!=i)c[j++]=v;w.push_back({c,7+i});}return w;}
G ext(G g,int a){int n=g.size();for(int x=a;x;x&=x-1)g[ix(x)]|=1<<n;g.push_back(a);return g;}
map<int,V> one;
using Tab=array<array<B,2>,64>;
vector<Tab> two(32768);bool usedTab[32768];B low[64][64];
void initTab(){array<int,8> p;iota(p.begin(),p.end(),0);do{
 if(p[0]>p[7])continue;int q=0;for(int i=1;i<8;i++){int u=min(p[i],p[i-1]),v=max(p[i],p[i-1]);q|=1<<(v*(v-1)/2+u);}
 one[q%2097152].push_back(q>>21);
 two[q%32768][q>>15&63][q>>27]|=B(1)<<(q>>21&63);usedTab[q%32768]=true;
}while(next_permutation(p.begin(),p.end()));for(int s=0;s<64;s++)for(int x=0;x<64;x++)low[s][x&s]|=B(1)<<x;}
bool path(const G&g){
 array<int,8>p;auto f=[&](auto&&self,int k,int allow)->bool{if(k==8)return true;int v=p[k-1];
 for(int t=g[v]&allow;t;t&=t-1){int b=t&-t;p[k]=ix(b);if(self(self,k+1,allow&~(b|g[v])))return true;}return false;};
 for(int i=0;i<(int)g.size();i++){p[0]=i;if(f(f,1,((1<<g.size())-1)^(1<<i))){
 for(int u=0;u<8;u++)for(int v=u+1;v<8;v++)assert(p[u]!=p[v]&&((g[p[u]]>>p[v]&1)==(v==u+1)));return true;}}
 return false;
}
vector<char> goods(const G&g,const vector<char>&old){
 int n=g.size(),f=(1<<n)-1,last=1<<(n-1);vector<char>ok(f+1,1);
 if(old.size())for(int a=0;a<=f;a++)ok[a]=old[a&(last-1)];
 for(int s=127;s<=f;s=nextset(s))if(old.empty()||(s&last)){
 auto it=one.find(code(g,s));if(it==one.end())continue;
 for(int p:it->second){int b=dep(p,s),z=f^s;for(int t=z;;t=(t-1)&z){ok[b|t]=0;if(!t)break;}}}
 return ok;
}
vector<D> domains(const G&g,const W&w,const vector<char>&ok){
 int n=g.size(),f=(1<<n)-1;vector<D>all,ds;
 for(int i=0;i<(int)w.size();i++){budget();const auto &c=w[i].c;int r=w[i].r;
 for(int v:c)assert(v!=r&&!(g[v]&(1<<r)));
 vector<char>seen(f+1),sub(f+1);vector<M>ms;C d;
 auto rec=[&](auto&&self,int j,int s,int esc)->void{
 if(j==5){if(!esc&&!seen[s]){seen[s]=1;ms.push_back({i,s,d});}return;}
 int v=c[j];for(int t=g[v]|(1<<v);t;t&=t-1){int b=t&-t,u=ix(b);d[j]=u;self(self,j+1,s|b,esc&~(b|g[u]));}};
 rec(rec,0,0,g[r]|(1<<r));
 for(auto m:ms)for(int t=(m.s-1)&m.s;t;t=(t-1)&m.s)sub[t]=1;
 for(auto m:ms)if(!sub[m.s]){int b=1<<r,z=f&~(b|m.s);assert(!(b&m.s));V v;
 for(int t=z;;t=(t-1)&z){if(ok[b|t])v.push_back(b|t);if(!t)break;}
 if(v.empty())return {{m,{}}};all.push_back({m,move(v)});}
 }
 sort(all.begin(),all.end(),[&](const D&a,const D&b){return make_tuple(a.v.size(),w[a.m.i].r,a.m.s,a.m.i)<make_tuple(b.v.size(),w[b.m.i].r,b.m.s,b.m.i);});
 V mark(f+1);int stamp=0;for(auto&d:all){++stamp;for(int a:d.v)mark[a]=stamp;bool keep=true;
 for(auto&e:ds){bool subset=true;for(int b:e.v)if(mark[b]!=stamp){subset=false;break;}if(subset){keep=false;break;}}
 if(keep)ds.push_back(move(d));}return ds;
}

struct AC {
 const G&g;vector<D>ds;int n,N,nw,chosen=-1,clock=0;
 V why,when,A,U;
 vector<B>live,tmp,dset;
 vector<pair<int,int>>blocks;
 map<int,vector<B>>cache;
 AC(const G&gg, vector<D> d):g(gg),ds(move(d)),n(g.size()),N(1<<n),nw(N/64),why(N,-1),when(N,-1),live(nw),tmp(nw),dset(nw){}
 const vector<B>&row(int a){
 auto it=cache.find(a);if(it!=cache.end())return it->second;
 budget();++nrows;
 if((cache.size()+1)*nw*8>80*1024*1024){reason="row-cache limit";throw 1;}
 vector<B>X(nw),Y(nw);
 for(auto [s,key]:blocks){auto &q=two[key][ex(a,s)];
 for(int e=0;e<2;e++){auto &v=e?Y:X;for(B z=q[e];z;z&=z-1){
 int b=dep(__builtin_ctzll(z),s),free=(N-1-s)>>6,base=b>>6;B lo=low[s&63][b&63];
 for(int t=free;;t=(t-1)&free){v[base|t]|=lo;if(!t)break;}
 }}}
 for(int i=0;i<nw;i++)X[i]=~(X[i]&Y[i]);
 X[a>>6]|=B(1)<<(a&63);
 return cache.emplace(a,move(X)).first->second;
 }
 void solve(){
 if(ds.empty()){reason="no forced move";throw 1;}
 if(ds[0].v.empty()){chosen=0;return;}
 for(auto&d:ds)for(int a:d.v){B b=B(1)<<(a&63);if(!(live[a>>6]&b)){U.push_back(a);live[a>>6]|=b;}}
 peak=max(peak,(int)U.size());
 for(int s=63;s<N;s=nextset(s)){int q=code(g,s);if(usedTab[q])blocks.push_back({s,q});}
 // Carry forward small support covers: if all cover members remain,
 // their previously established support still suffices as live shrinks.
 vector<V> covers(ds.size());vector<char>valid(ds.size());
 for(;;){
 bool change=false;
 for(int i=0;i<(int)ds.size();i++){
 if((i&31)==0)budget();
 if(valid[i]&&all_of(covers[i].begin(),covers[i].end(),[&](int a){return why[a]<0;}))continue;
 auto&cover=covers[i];cover.clear();valid[i]=1;
 fill(dset.begin(),dset.end(),0);V members;
 for(int a:ds[i].v)if(why[a]<0){members.push_back(a);dset[a>>6]|=B(1)<<(a&63);}
 if(members.empty()){chosen=i;return;}
 // Self-supported members are not included in the outstanding query.
 for(int j=0;j<nw;j++)tmp[j]=live[j]&~dset[j];
 // Prefer already cached support rows, then sparser witness types.
 stable_sort(members.begin(),members.end(),[&](int a,int b){
 return make_pair(!cache.count(a),wt(a))<make_pair(!cache.count(b),wt(b));});
 for(int a:members){
 auto &x=row(a);bool hit=false,remaining=false;
 for(int j=0;j<nw;j++){if(tmp[j]&x[j])hit=true;tmp[j]&=~x[j];if(tmp[j])remaining=true;}
 if(hit)cover.push_back(a);
 if(!remaining)break;
 }
 ++clock;
 for(int j=0;j<nw;j++){B z=tmp[j];if(z)change=true;live[j]&=~z;
 while(z){int a=64*j+__builtin_ctzll(z);z&=z-1;why[a]=i;when[a]=clock;}}
 }
 if(!change)break;}
 for(int i=0;i<(int)ds.size();i++){V v;for(int a:ds[i].v)if(why[a]<0)v.push_back(a);
 if(chosen<0||v.size()<A.size()){chosen=i;A=move(v);}}
 sort(A.begin(),A.end());
 }
};
long long nsingle=0,ndouble=0,nverify=0;
void replay(const G&g,const W&w,const AC&I){
 ++nverify;int n=g.size();vector<char>checked(I.ds.size()),done(1<<n);
 set<pair<int,int>>pairs;
 auto check=[&](int i){if(checked[i])return;checked[i]=1;
 auto m=I.ds[i].m;auto st=w[m.i];int s=0,esc=g[st.r]|(1<<st.r);
 for(int j=0;j<5;j++){int u=m.d[j],v=st.c[j];assert(v==u||(g[v]&(1<<u)));s|=1<<u;esc&=~(g[u]|(1<<u));}
 assert(s==m.s&&!esc);
 V keep;int calls=0;
 for(int a=0;a<(1<<n);a++)if((a&(1<<st.r))&&!(a&s)){
 if((++calls%128)==0)budget();
 if(path(ext(g,a)))++nsingle;else keep.push_back(a);}
 auto v=I.ds[i].v;sort(v.begin(),v.end());assert(v==keep);
 };
 auto reject=[&](auto&&self,int a)->void{
 if(done[a])return;budget();int i=I.why[a];assert(i>=0);check(i);
 for(int b:I.ds[i].v){
 if(I.when[b]>=0 && I.when[b]<I.when[a]){self(self,b);continue;}
 assert(a!=b);if(pairs.insert(minmax(a,b)).second){
 G h=ext(g,a);for(int e=0;e<2;e++)assert(path(ext(h,b|(e<<n))));++ndouble;}
 }done[a]=1;
 };
 check(I.chosen);for(int a:I.ds[I.chosen].v)
 if(!binary_search(I.A.begin(),I.A.end(),a))reject(reject,a);
}
struct Step{int n,r;C from,to;V surviving;};vector<Step>steps;
void tree(const G&g,const W&w,const vector<char>&parent){
 budget();if(++nodes>48){reason="node limit";throw 1;}int n=g.size();ord=max(ord,n);
 auto ok=goods(g,parent);AC I(g,domains(g,w,ok));I.solve();
 auto m=I.ds[I.chosen].m;steps.push_back({n,w[m.i].r,w[m.i].c,m.d,I.A});
 if(I.A.empty()){++leaves;if(!I.ds[I.chosen].v.empty())++jointLeaves;}
 else{
 if(n==18){reason="order 18";throw 1;}
 C c=m.d;sort(c.begin(),c.end());W w1=w;w1.push_back({c,n});
 for(int a:I.A)tree(ext(g,a),w1,ok);
 }
 replay(g,w,I);
}
int main(){
 initTab();auto w=init();int m,attempted=0;V closed;
 map<string,int>cuts;map<int,int>maxOrd;
 globalEnd=tim()+249;
 while(cin>>m){
 if(tim()>globalEnd)break;
 ++attempted;end1=min(globalEnd,tim()+1.35);peak=nodes=ord=leaves=jointLeaves=nrows=0;steps.clear();
 try{
 tree(seed(m),w,{});
 closed.push_back(m);cout<<"closed "<<m<<" nodes/leaves/jointLeaves/order/largestUnion/rows "
 <<nodes<<'/'<<leaves<<'/'<<jointLeaves<<'/'<<ord<<'/'<<peak<<'/'<<nrows<<endl;
 if(closed.size()<=2){for(auto &s:steps){cout<<" n="<<s.n<<" r="<<s.r<<" C=";for(int a:s.from)cout<<a<<'.';
 cout<<"->";for(int a:s.to)cout<<a<<'.';cout<<" survive";for(int a:s.surviving)cout<<' '<<a;cout<<endl;}}
 }catch(int){++cuts[reason];++maxOrd[ord];}
 if(attempted%35==0)cout<<"progress "<<attempted<<" last order/union/rows "<<ord<<'/'<<peak<<'/'<<nrows<<endl;
 }
 cout<<"attempted "<<attempted<<" closed "<<closed.size()<<" remaining "<<174-closed.size()<<endl;
 for(auto [k,v]:cuts)cout<<k<<':'<<v<<' ';cout<<endl;
 cout<<"cutoffs by largest reached order ";for(auto [k,v]:maxOrd)cout<<k<<':'<<v<<' ';cout<<endl;
 cout<<"nodes replayed (including partial trees) "<<nverify<<" single paths "<<nsingle<<" pair path doubles "<<ndouble<<endl;
}
'''
masks = """27 31 37 38 39 47 54 55 63 74 75 79 90 91 95 100 103 107 110 111 116 118 119 123 126 127 165 166 167 175 182 183 191 228 238 239 244 246 247 254 255 265 267 269 271 310 319 328 329 330 331 333 335 344 346 347 351 358 363 364 365 366 367 374 375 379 380 382 383 393 397 399 438 447 456 457 461 463 486 492 493 494 495 502 503 508 510 511 514 523 527 530 531 539 543 571 575 576 579 586 587 591 592 594 595 602 603 607 611 619 622 623 627 635 638 639 777 779 781 783 786 787 795 799 809 813 815 827 831 834 835 840 841 842 843 845 847 850 851 856 858 859 863 867 873 875 876 877 878 879 883 891 892 894 895 905 909 911 937 941 943 959 968 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023"""
assert len(set(masks.split())) == 174
with tempfile.TemporaryDirectory(prefix="p8-lazy-") as tmp:
    d=pathlib.Path(tmp)
    (d/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++20","-O3","-march=native",str(d/"scan.cpp"),"-o",str(d/"scan")],check=True)
    subprocess.run([str(d/"scan")],input=masks,text=True,check=True,timeout=264)
```
