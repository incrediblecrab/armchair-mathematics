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
#include <memory>
#include <tuple>
#include <vector>
using namespace std;
using B=uint64_t;
using C=array<int,4>;
constexpr int cap=35;
int low(B a){return __builtin_ctzll(a);}
int pc(B a){return __builtin_popcountll(a);}
B b(int v){return B(1)<<v;}
struct H {
 int n=0;
 array<B,cap> adj{};
 vector<B> masks{0};
 vector<pair<C,int>> req;
};
struct Columns{
 int nw;vector<B> col;
 Columns(const vector<B>& m,int n):nw((m.size()+63)/64),col(size_t(n)*nw){
  for(int j=0;j<int(m.size());j++)for(B t=m[j];t;t&=t-1)
   col[low(t)*nw+j/64]|=b(j%64);
 }
 const B* operator[](int v)const{return col.data()+v*nw;}
};
struct Filter{
 H& h;const vector<B>& raw;Columns col;vector<B> live;B all;int x;
 Filter(H& h,const vector<B>& raw):h(h),raw(raw),col(raw,h.n),
   live(col.nw,~B(0)),all(b(h.n)-1),x(h.n-1){}
 void forbid(int a,int c,int d,int e,B internal){
  const B *p=col[a],*q=a==c?nullptr:col[c],
   *s=d<0?nullptr:col[d],*t=d==e?nullptr:col[e];
  array<const B*,5> inside{};int ni=0;
  for(B z=internal;z;z&=z-1)inside[ni++]=col[low(z)];
  for(int j=0;j<col.nw;j++){
   B z=live[j]&(p[j]^(q?q[j]:0));
   if(s)z&=s[j]^(t?t[j]:0);
   if(z){for(int i=0;i<ni;i++)z&=~inside[i][j];live[j]&=~z;}
  }
 }
 void other(int a,int c,B in,int start,int v,int len,B free,B used){
  if(len==1){
   if(start<=v)forbid(a,c,start,v,in|(used&~(b(start)|b(v))));
   return;
  }
  B f=free&~h.adj[v];
  for(B z=free&h.adj[v];z;z&=z-1){
   int w=low(z);other(a,c,in,start,w,len-1,f,used|b(w));
  }
 }
 void left(int a,int c,int len,B used,B dom,B free){
  if(a<=c){
   B in=used&~(b(a)|b(c));
   if(len==6)forbid(a,c,-1,-1,in);
   else{
    B anti=all&~dom;
    if(pc(anti)>=6-len)for(B z=anti;z;z&=z-1){
     int w=low(z);
     other(a,c,in,w,w,6-len,anti&~b(w),b(w));
    }
   }
  }
  if(len==6)return;
  B f=free&~h.adj[a];
  for(B z=free&h.adj[a];z;z&=z-1){
   int w=low(z);
   left(w,c,len+1,used|b(w),dom|h.adj[w]|b(w),f);
  }
 }
 void right(int c,int len,B used,B rest,B free){
  left(x,c,len,used,rest|h.adj[x]|b(x),all&~(used|rest));
  if(len==6)return;
  B f=free&~h.adj[c];
  for(B z=free&h.adj[c];z;z&=z-1){
   int w=low(z);
   right(w,len+1,used|b(w),rest|h.adj[w]|b(w),f);
  }
 }
 void run(){
  if(h.n>=6)right(x,1,b(x),0,all&~b(x));
  h.masks.clear();
  for(size_t j=0;j<raw.size();j++)if(live[j/64]&b(j%64))h.masks.push_back(raw[j]);
 }
};
shared_ptr<H> add(const H& g,B m){
 auto p=make_shared<H>();H& h=*p;
 int x=g.n;h.n=x+1;h.req=g.req;h.adj=g.adj;h.adj[x]=m;
 for(B z=m;z;z&=z-1)h.adj[low(z)]|=b(x);
 vector<B> raw=g.masks;for(B u:g.masks)raw.push_back(u|b(x));
 Filter(h,raw).run();return p;
}
bool dfs(const H& h,int v,B f,int left){
 if(!left)return true;
 for(B z=h.adj[v]&f;z;z&=z-1)
  if(dfs(h,low(z),f&~h.adj[v],left-1))return true;
 return false;
}
bool p7(const H& h){
 for(int i=0;i<h.n;i++)if(dfs(h,i,(b(h.n)-1)^b(i),6))return true;
 return false;
}
shared_ptr<H> root(int m){
 H seed;seed.n=10;
 auto edge=[&](int i,int j){seed.adj[i]|=b(j);seed.adj[j]|=b(i);};
 for(int i=0;i<5;i++)edge(i,i+1);
 for(int i=0;i<4;i++){edge(i,6+i);edge(5,6+i);}
 int j=0;for(int u=6;u<10;u++)for(int v=u+1;v<10;v++,j++)if(m&(1<<j))edge(u,v);
 auto p=make_shared<H>();
 for(int i=0;i<10;i++){
  B adj=seed.adj[i]&(b(i)-1);
  if(!binary_search(p->masks.begin(),p->masks.end(),adj)){
   if(!p7(seed))abort();return {};
  }
  p=add(*p,adj);
 }
 if(p7(*p))abort();
 for(B t=0;t<1024;t++){
  H test=seed;test.n++;test.adj[10]=t;
  for(B z=t;z;z&=z-1)test.adj[low(z)]|=b(10);
  if(binary_search(p->masks.begin(),p->masks.end(),t)==p7(test))abort();
 }
 p->req.push_back({{0,1,2,3},5});
 for(int i=0;i<4;i++){C c{0,1,2,3};c[i]=4;sort(c.begin(),c.end());p->req.push_back({c,6+i});}
 return p;
}
constexpr int stride=cap;
vector<int> lookup(stride*stride*stride*stride),prefix{0};
vector<C> coords;
int key(C c){return ((c[0]*stride+c[1])*stride+c[2])*stride+c[3];}
void setup(){
 for(int d=0;d<cap;d++){
  for(int c=0;c<=d;c++)for(int b=0;b<=c;b++)for(int a=0;a<=b;a++){
   C t{a,b,c,d};int i=coords.size();coords.push_back(t);
   do{lookup[key(t)]=i;}while(next_permutation(t.begin(),t.end()));
  }
  prefix.push_back(coords.size());
 }
}
template<class F> void product(B a,B b,B c,B d,F fn){
 for(;a;a&=a-1){int i=low(a)*stride;
  for(B y=b;y;y&=y-1){int j=(i+low(y))*stride;
   for(B z=c;z;z&=z-1){
    const int *p=&lookup[(j+low(z))*stride];
    for(B t=d;t;t&=t-1)fn(p[low(t)]);
   }
  }
 }
}
struct Game{
 const H& h;int n,nc;B full;Columns col;
 array<B,cap> N{},dom{};
 vector<B> avoid,S,possible;
 array<array<B,256>,5> lut{};
 Game(const H& h):h(h),n(h.n),nc(prefix[n]),full(b(n)-1),col(h.masks,n),
 avoid(size_t(n)*n*col.nw),S(nc),possible(nc){
  for(int i=0;i<n;i++)N[i]=h.adj[i]|b(i);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){
   if(!(N[i]&~N[j]))dom[i]|=b(j);
   B* p=avoid.data()+(i*n+j)*col.nw;
   for(int w=0;w<col.nw;w++)p[w]=~(col[i][w]|col[j][w]);
  }
  for(int i=0;i*8<n;i++)for(int j=1;j<1<<min(8,n-8*i);j++)
   lut[i][j]=lut[i][j&(j-1)]|N[8*i+low(j)];
  for(int j=0;j<nc;j++){
   auto [a,c,d,e]=coords[j];
   S[j]=full&~(N[a]|N[c]|N[d]|N[e]);
   possible[j]=full&~(dom[a]|dom[c]|dom[d]|dom[e]);
  }
 }
 int F(int j,int r,int stop,vector<B>* out=nullptr){
  auto [a,c,d,e]=coords[j];
  const B *p=avoid.data()+(a*n+c)*col.nw,*q=avoid.data()+(d*n+e)*col.nw,*s=col[r];
  int cnt=0;
  for(int k=0;k<col.nw;k++){
   B z=p[k]&q[k]&s[k];
   cnt+=pc(z);
   if(cnt>=stop)return cnt;
   if(out)for(;z;z&=z-1)out->push_back(h.masks[64*k+low(z)]);
  }
  return cnt;
 }
 int solve(bool permit){
  vector<int> todo(nc),next,stamp(nc,-1);vector<B> seen(nc);
  for(int j=0;j<nc;j++)todo[j]=j;
  int rounds=0;
  while(!todo.empty()){
   vector<pair<int,B>> bad;
   for(int j:todo){
    B x=S[j],cover=lut[0][x&255]|lut[1][x>>8&255]|lut[2][x>>16&255]
                       |lut[3][x>>24&255]|lut[4][x>>32];
    B test=possible[j]&~(cover|seen[j]),gone=0;seen[j]|=test;
    for(;test;test&=test-1){int r=low(test);if(!permit||!F(j,r,1))gone|=b(r);}
    if(gone)bad.push_back({j,gone});
   }
   next.clear();
   for(auto [j,rs]:bad){auto [a,c,d,e]=coords[j];
    for(;rs;rs&=rs-1){
     int r=low(rs);B rb=b(r),z=~N[r];
     product(N[a]&z,N[c]&z,N[d]&z,N[e]&z,[&](int i){
      if(S[i]&rb){S[i]^=rb;if(stamp[i]!=rounds){stamp[i]=rounds;next.push_back(i);}}
     });
    }
   }
   if(!next.empty())rounds++;
   todo.swap(next);
  }
  return rounds;
 }
};
struct Choice{int j=-1,r=-1;vector<B> F;};
struct Step{shared_ptr<H> h;C d;B m;};
struct Count{long long br=0,dead=0,stalls=0,over=0,win=0;int n=0,rounds=0;};
void process(shared_ptr<H> h,vector<Step>& todo,Count& cnt,int mask,int mode){
 Game g(*h);int rounds=g.solve(true);
 cnt.rounds=max(cnt.rounds,rounds);cnt.n=max(cnt.n,h->n);
 for(auto [c,r]:h->req)if(!(g.S[lookup[key(c)]]&b(r))){cnt.dead++;return;}
 Choice ch;vector<int> stamp(g.nc,-1);
 using Key=tuple<int,int,int,int,int>;
 Key best{1000000000,0,0,0,0};
 for(auto [c,r]:h->req){
  product(g.N[c[0]],g.N[c[1]],g.N[c[2]],g.N[c[3]],[&](int j){
   if(stamp[j]==r)return;stamp[j]=r;
   if(g.S[j]&g.N[r])return;
   int count=g.F(j,r,get<0>(best)+1);
   if(!count)abort();
   if(count>get<0>(best))return;
   vector<B> opts;g.F(j,r,1000000000,&opts);
   int score=0,dist=1000;
   for(B m:opts){
    int nearest=h->n;
    for(int v=0;v<h->n;v++)
     nearest=min(nearest,pc((m^h->adj[v])&~b(v)));
    dist=min(dist,nearest);score+=pc(m);
   }
   Key k{count,mode==1?-dist:score,mode==1?score:-dist,-r,key(coords[j])};
   if(k<best){best=k;ch={j,r,move(opts)};}
  });
 }
 if(ch.j<0){
  Game exact(*h);int er=exact.solve(false);
  if(find(exact.S.begin(),exact.S.end(),B(0))!=exact.S.end()){cnt.stalls++;return;}
  if(p7(*h))abort();
  cnt.win++;cout<<"WITNESS mask "<<mask<<" adjacency";
  for(int i=0;i<h->n;i++)cout<<" "<<h->adj[i];
  long long safe=0;for(B s:exact.S)safe+=pc(s);
  cout<<" exact states, configs, rounds "<<safe<<" "<<g.nc<<" "<<er<<endl;return;
 }
 cnt.br++;
 if(h->n==cap){cnt.over+=ch.F.size();return;}
 for(auto it=ch.F.rbegin();it!=ch.F.rend();it++)todo.push_back({h,coords[ch.j],*it});
}
int main(){
 setup();using clock=chrono::steady_clock;auto t0=clock::now();
 auto sec=[&](){return chrono::duration<double>(clock::now()-t0).count();};
 vector<int> ms{31,52,55,62,63};vector<Count> stats(ms.size());
 vector<vector<Step>> jobs(ms.size());
 for(int i=0;i<int(ms.size());i++)process(root(ms[i]),jobs[i],stats[i],ms[i],1);
 bool any=true;
 while(any&&sec()<250){
  any=false;
  for(int i=0;i<int(ms.size())&&sec()<250;i++)if(!jobs[i].empty()){
   any=true;auto t=move(jobs[i].back());jobs[i].pop_back();
   auto h=add(*t.h,t.m);h->req.push_back({t.d,t.h->n});
   process(h,jobs[i],stats[i],ms[i],1);
  }
 }
 cout<<"mask branch contradiction maxOrder strictRounds stalls capFrontier timeFrontier witness\n";
 for(int i=0;i<int(ms.size());i++){
  auto s=stats[i];cout<<ms[i]<<" "<<s.br<<" "<<s.dead<<" "<<s.n<<" "<<s.rounds<<" "
   <<s.stalls<<" "<<s.over<<" "<<jobs[i].size()<<" "<<s.win<<"\n";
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
