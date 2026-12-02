```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="rim_shell_"))
print("work:", work, flush=True)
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
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
using L = uint64_t;
int pc(U x){return __builtin_popcount(x);}
int cap(int x){return pc(x)>=3?15:x;}
struct Group {int w; vector<U> m;};
using T=vector<Group>;
array<array<int,16>,24> pm;
struct Norm {int w;vector<int> p;};
Norm nm[7][4096];
void init(){
 array<int,4> p={0,1,2,3}; int k=0;
 do{for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)pm[k][m]|=1<<p[j];k++;}
 while(next_permutation(p.begin(),p.end()));
 for(int n=3;n<=6;n++)for(int w=0;w<(1<<(2*n));w++){
  int lab[4]={-1,-1,-1,-1},next=0,t=0;
  for(int j=0;j<n;j++){int c=w>>(2*j)&3;if(lab[c]<0)lab[c]=next++;t|=lab[c]<<(2*j);}
  auto &z=nm[n][w];z.w=t;
  for(int h=0;h<24;h++){bool ok=true;for(int c=0;c<4;c++)if(lab[c]>=0 && pm[h][1<<c]!=(1<<lab[c]))ok=false;if(ok)z.p.push_back(h);}
 }
}
void emit(vector<L>&v,int n,int w,U m){
 auto &z=nm[n][w];L high=L(z.w)<<24;
 for(int h:z.p){
  U s=0;if(!h)s=m;else for(int j=0;j<n;j++)s|=U(pm[h][m>>(4*j)&15])<<(4*j);
  v.push_back(high|s);
 }
}
T table(vector<L>&v){
 sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 T out;
 for(size_t i=0;i<v.size();){
  int w=v[i]>>24;size_t j=i;
  vector<U> a;while(j<v.size() && int(v[j]>>24)==w)a.push_back(v[j++]&0xffffff);
  sort(a.begin(),a.end(),[](U x,U y){int d=pc(x)-pc(y);return d?d>0:x<y;});
  vector<U> keep;
  for(U x:a){bool hit=false;for(U y:keep)if((x&y)==x){hit=true;break;}if(!hit)keep.push_back(x);}
  out.push_back({w,move(keep)});i=j;
 }
 return out;
}
// Does every row of b have a row of a with the same word and at least its seen sets?
bool covers(const T&a,const T&b){
 if(a.size()<b.size())return false;
 size_t i=0;
 for(auto &g:b){
  while(i<a.size()&&a[i].w<g.w)i++;
  if(i==a.size()||a[i].w!=g.w)return false;
  auto &s=a[i].m;
  for(U x:g.m){bool hit=false;for(U y:s)if((x&y)==x){hit=true;break;}if(!hit)return false;}
  i++;
 }
 return true;
}
struct Geo{int n=0,hi=0;array<int,6>a{};};
using P=array<int,6>;
P ident(){return {0,1,2,3,4,5};}
Geo permg(Geo g,P p){
 Geo h;h.n=g.n;
 for(int j=0;j<h.n;j++){
  h.hi|=((g.hi>>p[j])&1)<<j;
  for(int k=0;k<h.n;k++)h.a[j]|=((g.a[p[j]]>>p[k])&1)<<k;
 }
 return h;
}
L key(Geo g){
 L x=g.n;x=(x<<6)|g.hi;for(int j=0;j<6;j++)x=(x<<6)|g.a[j];return x;
}
vector<P> orders(int n){
 vector<P>o;for(int r=0;r<n;r++)for(int d:{1,-1}){P p=ident();for(int j=0;j<n;j++)p[j]=(r+d*j+n)%n;o.push_back(p);}return o;
}
T permt(const T&t,int n,P p){
 if(p==ident())return t;
 vector<L>v;
 for(auto &g:t){
  int w=0;for(int j=0;j<n;j++)w|=(g.w>>(2*p[j])&3)<<(2*j);
  for(U m:g.m){U s=0;for(int j=0;j<n;j++)s|=((m>>(4*p[j]))&15)<<(4*j);emit(v,n,w,s);}
 }
 return table(v);
}
void edge(Geo&g,int a,int b){g.a[a]|=1<<b;g.a[b]|=1<<a;}
struct State{
 Geo g;T t;vector<T> orbit;string path;bool live=true;int depth=0;
};
map<L,vector<shared_ptr<State>>> bucket;
vector<shared_ptr<State>> queue_;
long long tried=0,pruned=0,removed_=0,finishes=0;
void insert_(Geo g,T t,string path,int depth){
 tried++;
 L best=~L(0);P p=ident();
 auto os=orders(g.n);
 for(auto q:os){L k=key(permg(g,q));if(k<best){best=k;p=q;}}
 g=permg(g,p);t=permt(t,g.n,p);
 auto&b=bucket[best];
 for(auto&s:b)for(auto&u:s->orbit)if(covers(t,u)){pruned++;return;}
 for(auto&s:b)for(auto&u:s->orbit)if(covers(u,t)){s->live=false;s->t.clear();removed_++;break;}
 b.erase(remove_if(b.begin(),b.end(),[](auto&s){if(s->live)return false;s->orbit.clear();return true;}),b.end());
 auto s=make_shared<State>();s->g=g;s->t=move(t);s->depth=depth;
 path+="[";for(int j=0;j<g.n;j++)path+=char('0'+p[j]);s->path=path+"]";
 for(auto q:os)if(key(permg(g,q))==best){
  auto u=permt(s->t,g.n,q);bool dup=false;
  for(auto&v:s->orbit)if(covers(v,u)&&covers(u,v)){dup=true;break;}
  if(!dup)s->orbit.push_back(move(u));
 }
 b.push_back(s);queue_.push_back(s);
}
void seed(int n){
 Geo g;g.n=n;for(int j=0;j<n;j++)edge(g,j,(j+1)%n);
 vector<L> v;
 for(int w=0;w<(1<<(2*n));w++)if(nm[n][w].w==w){
  U m=0;for(int j=0;j<n;j++){
   int a=w>>(2*((j+n-1)%n))&3,b=w>>(2*((j+1)%n))&3;
   m|=U((1<<a)|(1<<b))<<(4*j);
  }emit(v,n,w,m);
 }
 insert_(g,table(v),"R"+to_string(n),0);
}
bool finish(const State&s,bool center){
 for(auto &g:s.t){
  int a=g.w&3,b=g.w>>2&3,c=g.w>>4&3;
  if(center){if(a!=b&&b!=c&&a!=c)return true;continue;}
  for(U m:g.m){
   bool ok=true;for(int j=0;j<3;j++)if(pc((m>>(4*j))&15)<2+(s.g.hi>>j&1))ok=false;
   if(ok)return true;
  }
 }
 return false;
}
void step(const State&s,bool add,int i,bool center){
 const Geo&g=s.g;int n=g.n,N=add?n+1:n-1;
 int a=add?i:(i+n-1)%n, b=(i+1)%n;
 if(!add && ((g.a[a]>>b)&1))return;
 int src[6],dst[7],k=0;
 for(int j=0;j<n;j++){if(add||j!=i)src[k++]=j;if(add&&j==i)src[k++]=n;}
 for(int j=0;j<N;j++)dst[src[j]]=j;
 Geo h;h.n=N;
 for(int j=0;j<N;j++){
  int x=src[j];
  if(x<n && (g.hi>>x&1))h.hi|=1<<j;
  for(int l=0;l<j;l++)if(x<n && src[l]<n && (g.a[x]>>src[l]&1))edge(h,j,l);
 }
 h.hi|=1<<dst[a]|1<<dst[b];
 if(add){edge(h,dst[a],dst[n]);edge(h,dst[b],dst[n]);if(center)h.hi|=1<<dst[n];}
 else edge(h,dst[a],dst[b]);
 vector<L> v;
 for(auto &gg:s.t){
  int col[7];for(int j=0;j<n;j++)col[j]=gg.w>>(2*j)&3;
  int A=1<<col[a],B=1<<col[b];
  for(int f=0;f<(add?4:1);f++){
   col[n]=f;int C=1<<col[add?n:i];
   if(center && pc(A|B|C)!=3)continue;
   int w=0;for(int j=0;j<N;j++)w|=col[src[j]]<<(2*j);
   for(U m:gg.m){
    if(!add && !center && pc((m>>(4*i))&15)<2+(g.hi>>i&1))continue;
    U z=0;
    for(int j=0;j<N;j++){
     int x=src[j],M=x==n?(A|B):int(m>>(4*x)&15);
     if(center&&(x==a||x==b||x==n))M=15;
     else if(x==a)M=cap(M|(add?C:B));
     else if(x==b)M=cap(M|(add?C:A));
     z|=U(M)<<(4*j);
    }
    emit(v,N,w,z);
   }
  }
 }
 insert_(h,table(v),s.path+" "+(add?"A":"D")+to_string(i)+(center?"c":"b"),s.depth+1);
}
int main(int argc,char**argv){
 init();int W=atoi(argv[1]),limit=atoi(argv[2]),seconds=atoi(argv[3]);
 auto start=chrono::steady_clock::now();seed(4);seed(5);
 size_t head=0;int last=-1;bool complete=true;
 for(;head<queue_.size();head++){
  auto ptr=queue_[head];if(!ptr->live)continue;
  // Transitions cannot remove their source since they change frontier length.
  const State&s=*ptr;int n=s.g.n;
  if(last!=s.depth){last=s.depth;cout<<"depth "<<last<<" queued "<<queue_.size()<<" live "<<queue_.size()-removed_<<" moves+seeds "<<tried<<endl;}
  if(n==3){for(bool c:{false,true}){finishes++;if(!finish(s,c)){cout<<"REJECT "<<s.path<<" F"<<(c?"c":"b")<<endl;return 0;}}}
  if(s.depth>=limit || chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds){complete=false;break;}
  if(n<W)for(int i=0;i<n;i++)for(bool c:{false,true})step(s,true,i,c);
  if(n>3)for(int i=0;i<n;i++)for(bool c:{false,true})step(s,false,i,c);
 }
 int by[7]={};size_t rows=0,maxrows=0;
 for(auto&kv:bucket)for(auto&s:kv.second){by[s->g.n]++;size_t r=0;for(auto&g:s->t)r+=g.m.size();rows+=r;maxrows=max(maxrows,r);}
 cout<<(complete?"CLOSED":"PARTIAL")<<" W="<<W<<" live(n=3..6)=";
 for(int n=3;n<=6;n++)cout<<by[n]<<" ";
 cout<<" shapes="<<bucket.size()<<" moves+seeds="<<tried<<" skipped="<<pruned<<" retired="<<removed_
 <<" finishes="<<finishes<<" rows="<<rows<<" maxrows="<<maxrows<<" head="<<head<<endl;
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
print("compiler:", cc, flush=True)
if cc:
    (work / "search.cpp").write_text(src)
    subprocess.run([cc, "-O3", "-std=c++17", str(work/"search.cpp"), "-o", str(work/"search")], check=True)
    subprocess.run([str(work/"search"), "5", "10000", "105"], check=True, timeout=130)
```
