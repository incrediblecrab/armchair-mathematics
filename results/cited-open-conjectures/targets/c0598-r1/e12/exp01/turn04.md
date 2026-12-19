```python
import pathlib, shutil, subprocess, tempfile
from time import monotonic

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;
using B=uint64_t;
using G=vector<int>;
using C=array<int,5>;
struct State { C c; int r; };
using W=vector<State>;
struct Move { int w,s; C d; };
struct Domain { Move m; vector<int> types,ids; };
int pc(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int extract(int x,int s){
#if defined(__BMI2__)
 return _pext_u32(x,s);
#else
 int v=0,i=0; for(;s;s&=s-1,++i) if(x&(s&-s))v|=1<<i; return v;
#endif
}
int deposit(int x,int s){
#if defined(__BMI2__)
 return _pdep_u32(x,s);
#else
 int v=0; for(;s;s&=s-1,x>>=1) if(x&1)v|=s&-s; return v;
#endif
}
int code(const G&g,int s){
 int old=0,k=0,q=0;
 for(;s;s&=s-1){int b=s&-s; q|=extract(g[ix(b)],old)<<(k*(k-1)/2);old|=b;++k;}
 return q;
}
map<int,vector<int>> singleTab;
vector<vector<array<int,3>>> pairTab(32768);
void tables(){
 array<int,8> p; iota(p.begin(),p.end(),0);
 do{
  if(p[0]>p[7])continue;
  int q=0;
  for(int j=1;j<8;++j){int a=min(p[j],p[j-1]),b=max(p[j],p[j-1]);q|=1<<(b*(b-1)/2+a);}
  singleTab[q&((1<<21)-1)].push_back(q>>21);
  pairTab[q&32767].push_back({(q>>15)&63,(q>>21)&63,q>>27});
 }while(next_permutation(p.begin(),p.end()));
}
G seed(int m){
 G g(12); auto edge=[&](int i,int j){g[i]|=1<<j;g[j]|=1<<i;};
 for(int i=0;i<6;++i)edge(i,i+1);
 for(int i=0;i<5;++i){edge(i,7+i);edge(6,7+i);}
 int h=0;for(int i=7;i<12;++i)for(int j=i+1;j<12;++j)if(m&(1<<h++))edge(i,j);
 return g;
}
W initial(){
 W w{{{0,1,2,3,4},6}};
 for(int i=0;i<5;++i){C c;int j=0;for(int v=0;v<6;++v)if(v!=i)c[j++]=v;w.push_back({c,7+i});}
 return w;
}
G extend(G g,int a){int n=g.size();for(int x=a;x;x&=x-1)g[ix(x)]|=1<<n;g.push_back(a);return g;}
long long paths1=0,pairs2=0,replayed=0,comparisons=0;
bool path(const G&g,array<int,8>* result=nullptr){
 array<int,8> p;int full=(1<<g.size())-1;
 auto go=[&](auto&&self,int len,int allow)->bool{
  if(len==8)return true;
  int u=p[len-1];
  for(int t=g[u]&allow;t;t&=t-1){int b=t&-t;p[len]=ix(b);if(self(self,len+1,allow&~(g[u]|b)))return true;}
  return false;
 };
 for(int v=0;v<(int)g.size();++v){p[0]=v;if(go(go,1,full^(1<<v))){
  for(int i=0;i<8;++i)for(int j=i+1;j<8;++j)
   assert(p[i]!=p[j] && ((g[p[i]]>>p[j])&1)==(j==i+1));
  if(result)*result=p;
  return true;
 }}
 return false;
}
vector<char> goods(const G&g,const vector<char>&parent){
 int n=g.size(),f=(1<<n)-1; vector<char> ok(f+1,1);
 if(!parent.empty())for(int i=0;i<=f;++i)ok[i]=parent[i&((1<<(n-1))-1)];
 int hi=parent.empty()?0:1<<(n-1);
 for(int s=127;s<=f;){if((s&hi)||!hi){
  auto it=singleTab.find(code(g,s));
  if(it!=singleTab.end())for(int p:it->second){
   int a=deposit(p,s),z=f^s;
   for(int t=z;;t=(t-1)&z){ok[t|a]=0;if(!t)break;}
  }
 }
 int lo=s&-s,v=s+lo;s=v+(((v^s)/lo)>>2);}
 return ok;
}
vector<Move> moves(const G&g,const W&w){
 int n=g.size();vector<Move> out;
 for(int k=0;k<(int)w.size();++k){
  auto [c,r]=w[k];for(int v:c)assert(v!=r && !(g[v]&(1<<r)));
  vector<char> seen(1<<n),sub(1<<n);vector<Move> mv;
  C d;
  auto go=[&](auto&&self,int i,int s,int esc)->void{
   if(i==5){if(!esc && !seen[s]){seen[s]=1;mv.push_back({k,s,d});}return;}
   int v=c[i];
   for(int t=g[v]|(1<<v);t;t&=t-1){int b=t&-t,j=ix(b);d[i]=j;self(self,i+1,s|b,esc&~(g[j]|b));}
  };
  go(go,0,0,g[r]|(1<<r));
  for(auto&m:mv)for(int t=(m.s-1)&m.s;t;t=(t-1)&m.s)sub[t]=1;
  for(auto&m:mv)if(!sub[m.s])out.push_back(m);
 }
 return out;
}
vector<Domain> minimalDomains(const G&g,const W&w,const vector<char>&ok){
 vector<Domain> all,ds;
 for(auto&m:moves(g,w)){
  int b=1<<w[m.w].r,f=((1<<g.size())-1)&~(m.s|b);assert(!(b&m.s));
  vector<int> v;
  for(int t=f;;t=(t-1)&f){if(ok[t|b])v.push_back(t|b);if(!t)break;}
  if(v.empty())return {{m,{},{}}};
  all.push_back({m,move(v),{}});
 }
 sort(all.begin(),all.end(),[&](const Domain&a,const Domain&b){
  return make_tuple(a.types.size(),w[a.m.w].r,a.m.s,a.m.w)<make_tuple(b.types.size(),w[b.m.w].r,b.m.s,b.m.w);
 });
 vector<int> marked(1<<g.size());int stamp=0;
 for(auto&d:all){++stamp;for(int a:d.types)marked[a]=stamp;
  bool redundant=false;
  for(auto&e:ds){
   bool subset=true;for(int a:e.types)if(marked[a]!=stamp){subset=false;break;}
   if(subset){redundant=true;break;}
  }
  if(!redundant)ds.push_back(move(d));
 }
 return ds;
}
struct Info{
 vector<int> U,id,why,when,A;
 vector<Domain> ds;
 int chosen=-1,mode=0;
};
double deadline,globalEnd;int used=0,limitNodes=48,maxDepth=6,maxU=3500;
map<string,int> cut;
bool analyse(const G&g,const W&w,const vector<char>&ok,Info&I){
 int n=g.size(),f=(1<<n)-1;
 auto& ds=I.ds;ds=minimalDomains(g,w,ok);
 if(ds.empty()){++cut["no forced move"];return false;}
 if(ds[0].types.empty()){I.chosen=0;I.mode=1;return true;}
 I.id.assign(f+1,-1);
 for(auto&d:ds)for(int a:d.types){
  if(I.id[a]<0){I.id[a]=I.U.size();I.U.push_back(a);}
  d.ids.push_back(I.id[a]);
 }
 int u=I.U.size(),nw=(u+63)/64;
 if(u>maxU){++cut["type limit"];return false;}
 vector<B>X(size_t(2)*u*nw),Q(64*nw);
 array<vector<int>,64>cls;
 for(int s=63,it=0;s<=f;++it){
  if(!(it%128) && now()>deadline){++cut["time"];return false;}
  auto&cases=pairTab[code(g,s)];
  if(!cases.empty()){
   for(auto&v:cls)v.clear();
   fill(Q.begin(),Q.end(),0);
   for(int i=0;i<u;++i){int p=extract(I.U[i],s);cls[p].push_back(i);Q[p*nw+i/64]|=B(1)<<(i%64);}
   for(auto [p,q,e]:cases)if(!cls[p].empty()&&!cls[q].empty()){
    const B*src=Q.data()+q*nw;
    for(int a:cls[p]){
     B* row=X.data()+(size_t(e)*u+a)*nw;
     for(int j=0;j<nw;++j)row[j]|=src[j];
    }
   }
  }
  int lo=s&-s,v=s+lo;s=v+(((v^s)/lo)>>2);
 }
 for(int i=0;i<u*nw;++i)X[i]=~(X[i]&X[u*nw+i]);
 for(int a=0;a<u;++a)X[a*nw+a/64]|=B(1)<<(a%64);
 I.why.assign(u,-1);I.when.assign(u,-1);
 vector<B>live(nw,~B(0)),support(nw);if(u%64)live.back()=(B(1)<<(u%64))-1;
 int stamp=0;
 for(;;){bool changed=false;
  for(int d=0;d<(int)ds.size();++d){
   fill(support.begin(),support.end(),0);bool nonempty=false;
   for(int a:ds[d].ids)if(I.why[a]<0){nonempty=true;
    for(int j=0;j<nw;++j)support[j]|=X[a*nw+j];
   }
   if(!nonempty){I.chosen=d;I.mode=2;return true;}
   ++stamp;
   for(int j=0;j<nw;++j){B z=live[j]&~support[j];if(z)changed=true;live[j]&=support[j];
    while(z){int a=64*j+__builtin_ctzll(z);z&=z-1;I.why[a]=d;I.when[a]=stamp;}
   }
  }
  if(!changed)break;
 }
 for(int d=0;d<(int)ds.size();++d){
  vector<int>a;for(int j:ds[d].ids)if(I.why[j]<0)a.push_back(I.U[j]);
  if(I.chosen<0 || a.size()<I.A.size()){I.chosen=d;I.A=move(a);}
 }
 sort(I.A.begin(),I.A.end());return true;
}
void replay(const G&g,const W&w,const Info&I){
 ++replayed;int n=g.size();const auto&ds=I.ds;
 vector<char>visited(ds.size()),done(I.U.size());
 set<pair<int,int>> incompat;
 auto verify=[&](int d){
  if(visited[d])return;
  visited[d]=1;
  auto m=ds[d].m;auto [c,r]=w[m.w];int s=0,esc=g[r]|(1<<r);
  for(int i=0;i<5;++i){int j=m.d[i];assert(c[i]==j || (g[c[i]]&(1<<j)));s|=1<<j;esc&=~(g[j]|(1<<j));}
  assert(s==m.s && !esc);
  vector<int> all;
  for(int a=0;a<(1<<n);++a)if((a&(1<<r))&&!(a&s)){
   if(path(extend(g,a)))++paths1;else all.push_back(a);
  }
  auto v=ds[d].types;sort(v.begin(),v.end());assert(v==all);
 };
 auto reject=[&](auto&&self,int a)->void{
  if(done[a])return;
  int d=I.why[a];assert(d>=0);verify(d);
  for(int b:ds[d].ids){
   if(I.when[b]>=0 && I.when[b]<I.when[a]){self(self,b);continue;}
   assert(a!=b);
   auto key=make_pair(min(a,b),max(a,b));
   if(incompat.insert(key).second){
    auto h=extend(g,I.U[a]);
    for(int e:{0,1})assert(path(extend(h,I.U[b]|(e<<n))));
    ++pairs2;
   }
  }
  done[a]=1;
 };
 int d=I.chosen;verify(d);
 for(int a:ds[d].types)if(!binary_search(I.A.begin(),I.A.end(),a)){assert(I.id[a]>=0);reject(reject,I.id[a]);}
}
int Nleaf,Njoint,most;
string proof;
bool tree(const G&g,const W&w,const vector<char>&parent,int depth,bool record){
 if(++used>limitNodes){++cut["nodes"];return false;}
 if(now()>deadline){++cut["time"];return false;}
 auto ok=goods(g,parent);Info I;if(!analyse(g,w,ok,I))return false;
 if(record){
  auto m=I.ds[I.chosen].m;ostringstream ss;ss<<" ["<<g.size()<<":r"<<w[m.w].r<<",";
  for(int x:w[m.w].c)ss<<x<<'.';ss<<"->";for(int x:m.d)ss<<x<<'.';ss<<"{";
  for(int a:I.A)ss<<a<<',';ss<<"}]";proof+=ss.str();
 }
 if(I.A.empty()){++Nleaf;Njoint+=I.mode==2;}
 else{
  if(depth==maxDepth){++cut["depth"];return false;}
  C d=I.ds[I.chosen].m.d;sort(d.begin(),d.end());W w1=w;w1.push_back({d,(int)g.size()});
  for(int a:I.A)if(!tree(extend(g,a),w1,ok,depth+1,record))return false;
 }
 most=max(most,(int)g.size());
 replay(g,w,I);
 return true;
}
int main(){
 tables();globalEnd=now()+246;auto w=initial();
 set<int>rootJoint{5,7,11,15,23,59,71,87,133,135,143,263,391,538,792,794};
 vector<int> open;
 for(int m=0;m<1024;++m){
  auto g=seed(m);if(path(g)||rootJoint.count(m))continue;
  auto ds=minimalDomains(g,w,goods(g,{}));if(!ds.empty()&&!ds[0].types.empty())open.push_back(m);
 }
 cout<<"recovered open list "<<open.size()<<endl;assert(open.size()==187);
 int attempted=0;vector<int>closed,unresolved;
 for(int m:open){
  if(now()>=globalEnd)break;
  // Per-mask time and work cutoffs; neither is a contradiction.
  deadline=min(globalEnd,now()+1.75);used=0;Nleaf=Njoint=most=0;proof.clear();
  bool record=closed.size()<2;
  bool won=tree(seed(m),w,{},0,record);++attempted;
  if(won){closed.push_back(m);cout<<"closed "<<m<<" nodes/leaves/jointLeaves/maxOrder "<<used<<'/'<<Nleaf<<'/'<<Njoint<<'/'<<most;
   if(record)cout<<proof;cout<<endl;}
  else unresolved.push_back(m);
  if(attempted%30==0)cout<<"progress "<<attempted<<" closed "<<closed.size()<<endl;
 }
 cout<<"attempted "<<attempted<<" closed "<<closed.size()<<" unresolved overall "<<187-closed.size()<<endl;
 cout<<"closed masks:";for(int m:closed)cout<<' '<<m;cout<<endl;
 cout<<"attempted unresolved:";for(int m:unresolved)cout<<' '<<m;cout<<endl;
 for(auto&[s,k]:cut)cout<<s<<'='<<k<<' ';
 cout<<"replayed (including completed subtrees) "<<replayed<<" single paths "<<paths1<<" pair path doubles "<<pairs2<<endl;
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("No C++ compiler; native depth search not run.")
else:
    with tempfile.TemporaryDirectory(prefix="joint-depth-") as tmp:
        d=pathlib.Path(tmp)
        (d/"scan.cpp").write_text(source)
        subprocess.run([cc,"-std=c++17","-O3","-march=native",str(d/"scan.cpp"),"-o",str(d/"scan")],check=True)
        subprocess.run([str(d/"scan")],check=True,timeout=275)
```
