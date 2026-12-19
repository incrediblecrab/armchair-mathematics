```python
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <memory>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using B=uint64_t;
using C=array<int,4>;
constexpr int CAP=40;
int lo(B x){return __builtin_ctzll(x);}
int pop(B x){return __builtin_popcountll(x);}
B bit(int i){return B(1)<<i;}
struct H{
 int n=0;
 array<B,CAP> a{};
 vector<B> ms{0};
 vector<pair<C,int>> req;
};
struct Columns{
 int nw;vector<B> col;
 Columns(const vector<B>& ms,int n):nw((ms.size()+63)/64),col(size_t(n)*nw){
  for(int j=0;j<int(ms.size());j++)for(B s=ms[j];s;s&=s-1)
   col[lo(s)*nw+j/64]|=bit(j%64);
 }
 const B* operator[](int i)const{return col.data()+i*nw;}
};
struct Filter{
 H& h;const vector<B>& raw;Columns cols;vector<B> live;int x;B full;
 Filter(H& h,const vector<B>& raw):h(h),raw(raw),cols(raw,h.n),
  live(cols.nw,~B(0)),x(h.n-1),full(bit(h.n)-1){}
 void forbid(int a,int c,int d,int e,B interior){
  const B *p=cols[a],*q=a==c?nullptr:cols[c],
   *s=d<0?nullptr:cols[d],*t=d==e?nullptr:cols[e];
  array<const B*,5> inner{};int ni=0;
  for(B z=interior;z;z&=z-1)inner[ni++]=cols[lo(z)];
  for(int j=0;j<cols.nw;j++){
   B z=live[j]&(p[j]^(q?q[j]:0));
   if(s)z&=s[j]^(t?t[j]:0);
   if(z){for(int i=0;i<ni;i++)z&=~inner[i][j];live[j]&=~z;}
  }
 }
 void second(int a,int c,B in,int start,int v,int len,B free,B used){
  if(len==1){
   if(start<=v)forbid(a,c,start,v,in|(used&~(bit(start)|bit(v))));
   return;
  }
  for(B z=free&h.a[v];z;z&=z-1){
   int w=lo(z);second(a,c,in,start,w,len-1,free&~h.a[v],used|bit(w));
  }
 }
 void left(int a,int c,int len,B used,B dom,B free){
  if(a<=c){
   B in=used&~(bit(a)|bit(c));
   if(len==6)forbid(a,c,-1,-1,in);
   else{
    B anti=full&~dom;
    if(pop(anti)>=6-len)for(B z=anti;z;z&=z-1){
     int w=lo(z);second(a,c,in,w,w,6-len,anti&~bit(w),bit(w));
    }
   }
  }
  if(len==6)return;
  for(B z=free&h.a[a];z;z&=z-1){
   int w=lo(z);left(w,c,len+1,used|bit(w),dom|h.a[w]|bit(w),free&~h.a[a]);
  }
 }
 void right(int c,int len,B used,B rest,B free){
  left(x,c,len,used,rest|h.a[x]|bit(x),full&~(used|rest));
  if(len==6)return;
  for(B z=free&h.a[c];z;z&=z-1){
   int w=lo(z);right(w,len+1,used|bit(w),rest|h.a[w]|bit(w),free&~h.a[c]);
  }
 }
 void run(){
  if(h.n>=6)right(x,1,bit(x),0,full&~bit(x));
  h.ms.clear();
  for(size_t j=0;j<raw.size();j++)if(live[j/64]&bit(j%64))h.ms.push_back(raw[j]);
 }
};
shared_ptr<H> add(const H& g,B m){
 auto p=make_shared<H>();auto& h=*p;int x=g.n;
 h.n=x+1;h.req=g.req;h.a=g.a;h.a[x]=m;
 for(B z=m;z;z&=z-1)h.a[lo(z)]|=bit(x);
 vector<B> raw=g.ms;for(B u:g.ms)raw.push_back(u|bit(x));
 Filter(h,raw).run();return p;
}
bool dfs(const H& h,int v,B f,int left){
 if(!left)return true;
 for(B z=h.a[v]&f;z;z&=z-1)
  if(dfs(h,lo(z),f&~h.a[v],left-1))return true;
 return false;
}
bool p7(const H& h){
 for(int i=0;i<h.n;i++)if(dfs(h,i,(bit(h.n)-1)^bit(i),6))return true;
 return false;
}
shared_ptr<H> root(int m){
 H seed;seed.n=10;
 auto edge=[&](int i,int j){seed.a[i]|=bit(j);seed.a[j]|=bit(i);};
 for(int i=0;i<5;i++)edge(i,i+1);
 for(int i=0;i<4;i++){edge(i,6+i);edge(5,6+i);}
 int j=0;for(int u=6;u<10;u++)for(int v=u+1;v<10;v++,j++)if(m&(1<<j))edge(u,v);
 auto p=make_shared<H>();
 for(int i=0;i<10;i++){
  B adj=seed.a[i]&(bit(i)-1);
  if(!binary_search(p->ms.begin(),p->ms.end(),adj))return {};
  p=add(*p,adj);
 }
 if(p7(*p))abort();
 p->req.push_back({{0,1,2,3},5});
 for(int i=0;i<4;i++){
  C c{0,1,2,3};c[i]=4;sort(c.begin(),c.end());p->req.push_back({c,6+i});
 }
 return p;
}
vector<C> coords;
vector<int> lookup(CAP*CAP*CAP*CAP),prefix{0};
int key(C d){return ((d[0]*CAP+d[1])*CAP+d[2])*CAP+d[3];}
void setup(){
 for(int d=0;d<CAP;d++){
  for(int c=0;c<=d;c++)for(int b=0;b<=c;b++)for(int a=0;a<=b;a++){
   C t{a,b,c,d};int i=coords.size();coords.push_back(t);
   do{lookup[key(t)]=i;}while(next_permutation(t.begin(),t.end()));
  }
  prefix.push_back(coords.size());
 }
}
template<class F> void product(B a,B b,B c,B d,F fn){
 for(;a;a&=a-1){int i=lo(a)*CAP;
  for(B y=b;y;y&=y-1){int j=(i+lo(y))*CAP;
   for(B z=c;z;z&=z-1){
    const int *p=&lookup[(j+lo(z))*CAP];
    for(B t=d;t;t&=t-1)fn(p[lo(t)]);
   }
  }
 }
}
bool bysize(B a,B b){int x=pop(a),y=pop(b);return x!=y?x<y:a<b;}
bool match(const array<B,CAP>& N,const C& d,B need,int avail){
 if(!need)return true;
 int v=lo(need);
 for(int z=avail;z;z&=z-1){
  int i=lo(z);
  if((N[d[i]]&bit(v))&&match(N,d,need&(need-1),avail^(1<<i)))return true;
 }
 return false;
}
struct Obl{int r,j;vector<B> opts;};
struct Game{
 const H& h;int n;B full;array<B,CAP>N{};
 array<bool,CAP> built{};
 array<vector<B>,CAP> hits;
 Game(const H& h):h(h),n(h.n),full(bit(n)-1){
  for(int i=0;i<n;i++)N[i]=h.a[i]|bit(i);
 }
 void trans(const vector<B>& fam,int start,B chosen,int depth,vector<B>& out){
  for(int i=start;i<int(fam.size());i++)if(!(fam[i]&chosen)){
   if(depth<4)for(B t=fam[i];t;t&=t-1)
     trans(fam,i+1,chosen|(t&-t),depth+1,out);
   return;
  }
  out.push_back(chosen);
 }
 void build(int r){
  built[r]=true;B allowed=0;
  for(B t=full&~N[r];t;t&=t-1)allowed|=N[lo(t)];
  vector<B> fam;
  for(B m:h.ms)if(m&bit(r)){
   B f=m&allowed;if(!f)return;fam.push_back(f);
  }
  sort(fam.begin(),fam.end(),bysize);
  vector<B> reduced;
  for(B m:fam){
   bool redundant=false;
   for(B s:reduced)if(!(s&~m)){redundant=true;break;}
   if(!redundant)reduced.push_back(m);
  }
  vector<B> out;trans(reduced,0,0,0,out);
  sort(out.begin(),out.end(),bysize);
  for(B m:out){
   bool redundant=false;
   for(B s:hits[r])if(!(s&~m)){redundant=true;break;}
   if(!redundant)hits[r].push_back(m);
  }
 }
 B reachable(const C& d)const{return N[d[0]]|N[d[1]]|N[d[2]]|N[d[3]];}
 // A safe old reply can be duplicated as a true twin: an induced P7
 // cannot use both twins. Thus whenever ANY old reply was initially
 // safe, a fresh reply also exists. The optimistic operator is already
 // at its fixed point after one application. A defeating destination
 // must hit all admissible masks containing r. Match each member of
 // a minimal hitting set to a different cop; unassigned cops may pass.
 bool survives(const C& c,int r,B reach){
  if(reach&bit(r))return false;
  if(!built[r])build(r);
  for(B s:hits[r])if(!(s&~reach)&&match(N,c,s,15))return false;
  return true;
 }
 bool dead(){
  for(auto [c,r]:h.req)if(!survives(c,r,reachable(c)))return true;
  return false;
 }
 vector<Obl> choices(){
  int nc=prefix[n];vector<int> stamp(nc,-1);
  vector<Obl> best;int limit=1000000000;
  for(auto [c,r]:h.req){
   product(N[c[0]],N[c[1]],N[c[2]],N[c[3]],[&](int j){
    if(stamp[j]==r)return;stamp[j]=r;
    C d=coords[j];B reach=reachable(d);
    for(B s=N[r]&~reach;s;s&=s-1)
     if(survives(d,lo(s),reach))return;
    B ds=bit(d[0])|bit(d[1])|bit(d[2])|bit(d[3]);
    vector<B> opts;
    for(B m:h.ms)if((m&bit(r))&&!(m&ds)){
     opts.push_back(m);if(int(opts.size())>limit)return;
    }
    int sz=opts.size();if(!sz)abort();
    if(sz<limit){best.clear();limit=sz;}
    best.push_back({r,j,move(opts)});
   });
  }
  return best;
 }
};
struct Kid{shared_ptr<H> h;C d;};
struct Counters{long long b=0,l=0,stall=0,cap=0,trial=0;int order=0;};
void process(shared_ptr<H> h,vector<Kid>& stack,Counters& s){
 Game g(*h);s.order=max(s.order,h->n);
 if(g.dead()){s.l++;return;}
 auto moves=g.choices();
 if(moves.empty()){s.stall++;return;}
 if(h->n==CAP){s.cap+=moves[0].opts.size();return;}
 // Rank equal-sized exhaustive branches by actual child contradictions.
 // A discarded trial is never counted as a proof node.
 map<B,shared_ptr<H>> ext;
 map<B,unique_ptr<Game>> games;
 map<B,bool> olddead;
 auto assess=[&](B m,C d){
  if(!ext.count(m)){
   auto ch=add(*h,m);ext[m]=ch;games[m]=make_unique<Game>(*ch);
   olddead[m]=games[m]->dead();s.trial++;
  }
  Game& sub=*games[m];
  return olddead[m]||!sub.survives(d,h->n,sub.reachable(d));
 };
 auto score=[&](const Obl& o){
  int dist=h->n,weight=0;
  for(B m:o.opts){
   for(int i=0;i<h->n;i++)dist=min(dist,pop((m^h->a[i])&~bit(i)));
   weight+=pop(m);
  }
  return make_tuple(-dist,weight,-o.r,key(coords[o.j]));
 };
 sort(moves.begin(),moves.end(),[&](const Obl& a,const Obl& b){return score(a)<score(b);});
 int bi=0,num=1000000000;
 int budget=moves[0].opts.size()==1?4:12;
 for(int k=0;k<int(moves.size())&&k<budget;k++){
  C d=coords[moves[k].j];int alive=0;
  for(B m:moves[k].opts)if(!assess(m,d)&&++alive>=num)break;
  if(alive<num){num=alive;bi=k;if(!num)break;}
 }
 auto& o=moves[bi];C d=coords[o.j];s.b++;
 for(B m:o.opts){
  s.order=max(s.order,h->n+1);
  if(assess(m,d))s.l++;
  else stack.push_back({ext[m],d});
 }
}
int main(){
 setup();using clock=chrono::steady_clock;auto start=clock::now();
 auto sec=[&](){return chrono::duration<double>(clock::now()-start).count();};
 vector<int> masks{31,55,62,63};vector<Counters> stats(4);vector<vector<Kid>> jobs(4);
 for(int i=0;i<4;i++)process(root(masks[i]),jobs[i],stats[i]);
 bool any=true;
 while(any&&sec()<250){
  any=false;
  for(int i=0;i<4&&sec()<250;i++)if(!jobs[i].empty()){
   any=true;auto kid=move(jobs[i].back());jobs[i].pop_back();
   kid.h->req.push_back({kid.d,kid.h->n-1});process(kid.h,jobs[i],stats[i]);
  }
 }
 cout<<"mask branch contradiction maxOrder stalled capFrontier timeFrontier trialExtensions\n";
 for(int i=0;i<4;i++){
  auto s=stats[i];cout<<masks[i]<<" "<<s.b<<" "<<s.l<<" "<<s.order<<" "<<s.stall<<" "
     <<s.cap<<" "<<jobs[i].size()<<" "<<s.trial<<endl;
 }
 cout<<"elapsed "<<sec()<<endl;
}
'''
cc = shutil.which('g++') or shutil.which('clang++')
with tempfile.TemporaryDirectory() as td:
    f, exe = Path(td)/'s.cc', Path(td)/'s'
    f.write_text(src)
    subprocess.run([cc, '-O3', '-std=c++17', str(f), '-o', str(exe)], check=True)
    subprocess.run([str(exe)], check=True)
```
