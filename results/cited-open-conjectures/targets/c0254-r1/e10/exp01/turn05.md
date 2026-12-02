```python
from pathlib import Path
import subprocess, tempfile, time

# Generate the order-18 parents afresh. For order 20, discard an insertion
# early only with a bridge-cut obstruction or a constructive 3-edge-coloring.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
constexpr int N=24;
U b(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
#define EACH(i,x) for(U Q##i=(x);Q##i;Q##i&=Q##i-1)if(int i=lo(Q##i);true)
struct G{
 int n=0;array<U,N>a{};
 void add(int i,int j){assert(i!=j&&!(a[i]&b(j)));a[i]|=b(j);a[j]|=b(i);}
 void del(int i,int j){assert(a[i]&b(j));a[i]^=b(j);a[j]^=b(i);}
 vector<pair<int,int>> edges()const{vector<pair<int,int>>e;for(int i=0;i<n;i++)EACH(j,a[i]&~(b(i+1)-1))e.emplace_back(i,j);return e;}
 int port()const{for(int i=0;i<n;i++)if(pc(a[i])==2)return i;abort();}
};
G decode(const string&s){G g;g.n=s.size()/3;for(int i=0;i<g.n;i++)for(int j=0;j<3;j++){int h=s[3*i+j]-'A';if(h<N)g.a[i]|=b(h);}return g;}
using C=array<int,N>;using Z=array<uint64_t,N>;
int ranks(int n,const Z&z,C&c){C ix{};iota(ix.begin(),ix.end(),0);sort(ix.begin(),ix.begin()+n,[&](int i,int j){return z[i]<z[j];});int k=0;for(int i=0;i<n;i++){k+=i&&z[ix[i]]!=z[ix[i-1]];c[ix[i]]=k;}return k+1;}
void canonrec(const G&g,C c,int k,string&best){
 Z z{};while(k<g.n){for(int i=0;i<g.n;i++){int t[3]{},h=0;EACH(j,g.a[i])t[h++]=1+c[j];if(t[0]>t[1])swap(t[0],t[1]);if(t[1]>t[2])swap(t[1],t[2]);if(t[0]>t[1])swap(t[0],t[1]);z[i]=(((c[i]*32+t[0])*32+t[1])*32+t[2]);}int m=ranks(g.n,z,c);if(k==m)break;k=m;}
 if(k==g.n){string s(3*k,'_');for(int i=0;i<k;i++){int h=3*c[i];EACH(j,g.a[i])s[h++]='A'+c[j];sort(s.begin()+3*c[i],s.begin()+h);}if(best.empty()||s<best)best=move(s);return;}
 array<U,N> cell{};for(int i=0;i<g.n;i++)cell[c[i]]|=b(i);int h=-1;for(int i=0;i<k;i++)if(pc(cell[i])>1&&(h<0||pc(cell[i])<pc(cell[h])))h=i;
 U seen=0;EACH(v,cell[h]){bool skip=false;EACH(w,seen)if(!((g.a[v]^g.a[w])&~(b(v)|b(w)))){skip=true;break;}if(skip)continue;seen|=b(v);C d=c;for(int i=0;i<g.n;i++)d[i]+=(c[i]>h||(c[i]==h&&i!=v));canonrec(g,d,k+1,best);}
}
string canon(const G&g){Z z{};C c{};for(int i=0;i<g.n;i++){U seen=b(i),layer=g.a[i];while(layer){z[i]=32*z[i]+pc(layer);seen|=layer;U t=0;EACH(j,layer)t|=g.a[j];layer=t&~seen;}z[i]=4*z[i]+pc(g.a[i]);}string s;int k=ranks(g.n,z,c);canonrec(g,c,k,s);return s;}
G ins(G g,int x,int y){int p=g.n++;g.del(x,y);g.add(x,p);g.add(y,p);return g;}
G ins2(const G&h,pair<int,int>e,pair<int,int>f){G g=ins(h,e.first,e.second);g=ins(g,f.first,f.second);g.add(h.n,h.n+1);return g;}
G diamond(G g,int u,int v){int x=g.n++,y=g.n++,p=g.n++,q=g.n++;g.del(u,v);g.add(u,x);g.add(v,y);g.add(x,p);g.add(x,q);g.add(y,p);g.add(y,q);g.add(p,q);return g;}
vector<G>K[N],A[N];
template<class F> void bridges(int n,F emit){for(int s=5;s<=n-s;s+=2)for(int i=0;i<int(A[s].size());i++)for(int j=(2*s==n?i:0);j<int(A[n-s].size());j++){G g=A[s][i];const G&h=A[n-s][j];g.n=n;for(int k=0;k<h.n;k++)g.a[s+k]=h.a[k]<<s;g.add(A[s][i].port(),s+h.port());emit(g);}}
bool red(const G&g,int i,int j){U a=g.a[i]^b(j),c=g.a[j]^b(i);return a!=c&&!(g.a[lo(a)]&(a&(a-1)))&&!(g.a[lo(c)]&(c&(c-1)));}
uint64_t score(const G&g,int i,int j){U layer=b(i)|b(j),seen=layer;uint64_t z=0;for(int k=0;k<8;k++){U t=0;EACH(v,layer)t|=g.a[v];layer=t&=~seen;seen|=t;z=32*z+pc(t);if(!t)return z<<(5*(7-k));}return z;}
bool keep(const G&g,int x,int y){auto z=score(g,x,y);for(int i=0;i<g.n;i++)EACH(j,g.a[i]&~(b(i+1)-1))if(red(g,i,j)&&score(g,i,j)>z)return false;return true;}
void low(){
 int check[]={1,1,2,4,5,19,19,114,85,839,509,7618,4060,0,41301};
 for(int n=4;n<=18;n++){if(n==15||n==17)continue;set<string> names;auto emit=[&](const G&g){names.insert(canon(g));};
  if(n%2){
   for(const G&g:K[n-1])for(auto [x,y]:g.edges())emit(ins(g,x,y));
   for(G g:A[n-2]){int p=g.port(),x=lo(g.a[p]),y=lo(g.a[p]^b(x)),u=g.n++,v=g.n++;g.del(p,x);g.del(p,y);g.add(x,u);g.add(y,v);g.add(p,u);g.add(p,v);g.add(u,v);emit(g);}
   for(G g:A[n-4]){int p=g.port(),x=g.n++,y=g.n++,z=g.n++,t=g.n++;g.add(p,x);g.add(x,y);g.add(x,z);g.add(y,z);g.add(y,t);g.add(z,t);emit(g);}
  }else if(n==4){G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.add(i,j);emit(g);}
  else{
   for(const G&g:K[n-2]){auto e=g.edges();for(int i=0;i<int(e.size());i++)for(int j=0;j<i;j++){G h=ins2(g,e[i],e[j]);if(keep(h,n-2,n-1))emit(h);}}
   for(const G&g:K[n-4])for(auto [x,y]:g.edges())emit(diamond(g,x,y));bridges(n,emit);
  }
  assert(int(names.size())==check[n-4]);for(const auto&s:names)(n%2?A[n]:K[n]).push_back(decode(s));cout<<(n%2?"A":"K")<<n<<"="<<names.size()<<" "<<flush;
 }cout<<endl;
}
using E=vector<pair<int,int>>;
using Blocks=array<U,32>;
bool bridgefilter(const G&g,const E&e,Blocks&block){
 bool any=false;U all=b(g.n)-1;
 for(int k=0;k<int(e.size());k++){auto [u,v]=e[k];U seen=b(u),layer=g.a[u]^b(v);
  while(layer&&!(layer&b(v))){seen|=layer;U t=0;EACH(i,layer)t|=g.a[i];layer=t&~seen;}
  if(layer)continue;any=true;U side=0;
  for(int j=0;j<int(e.size());j++)if(j!=k&&(seen&b(e[j].first)))side|=b(j);
  U other=(b(e.size())-1)^side^b(k);
  EACH(i,side)block[i]|=side|b(k);EACH(i,other)block[i]|=other|b(k);block[k]=~U(0);
 }return any;
}
struct Match{
 const G&g;int mate[N],ix[N][N]{};Blocks*block;
 Match(const G&h,const E&e,Blocks*d):g(h),block(d){for(int i=0;i<int(e.size());i++){auto [x,y]=e[i];ix[x][y]=ix[y][x]=i;}}
 bool rec(U left){if(!left){
   U rem=b(g.n)-1,cycles[N]{};int k=0;
   while(rem){int x=lo(rem),prev=-1,v=x,len=0;U m=0;do{
     rem^=b(v);U nb=g.a[v]^b(mate[v]);if(prev>=0)nb^=b(prev);int w=lo(nb);
     if(block)m|=b(ix[v][w]);prev=v;v=w;++len;
    }while(v!=x);if(len&1)return false;cycles[k++]=m;}
   if(!block)return true;
   for(int j=0;j<k;j++)EACH(i,cycles[j])(*block)[i]|=cycles[j];
   return false;
  }
  int x=lo(left);U opts=g.a[x]&left;
  EACH(y,opts){mate[x]=y;mate[y]=x;if(rec(left^b(x)^b(y)))return true;}return false;
 }
 bool run(){return rec(b(g.n)-1);}
};
struct NAE{
 U pairm[N][N]{},co[N]{},all;int n,nb;
 explicit NAE(const G&g):all(b(g.n)-1),n(g.n){for(int i=0;i<n;i++)EACH(j,g.a[i])EACH(k,g.a[i]&~(b(j+1)-1)){tr(i,j,k);tr(j,k,i);tr(k,i,j);}}
 void tr(int i,int j,int k){pairm[i][j]|=b(k);pairm[j][i]|=b(k);co[i]|=b(j);co[j]|=b(i);}
 U go(U B,U W,U x,U y){
  while(x||y){if((x&(y|W))||(y&B))return 0;bool black=x;U &pending=black?x:y,&opp=black?y:x,&cur=black?B:W;int i=lo(pending);pending&=pending-1;if(cur&b(i))continue;
   EACH(j,cur&co[i])opp|=pairm[i][j];cur|=b(i);if(pc(cur)>(black?nb:n-nb))return 0;opp&=~(black?W:B);}
  U r=all&~(B|W);if(!r)return B;
  if(pc(B)==nb)return go(B,W,0,r);if(pc(W)==n-nb)return go(B,W,r,0);
  int v=-1,hi=-1;EACH(i,r){int s=pc(co[i]&(B|W));if(s>hi){v=i;hi=s;}}U ans=go(B,W,b(v),0);return ans?ans:go(B,W,0,b(v));
 }
 U solve(int p,bool black,int d){nb=(n-1+d)/2+1;return go(0,0,b(n-1)|(black?b(p):0),black?0:b(p));}
};
int main(){
 low();set<string> targets;long long residual=0,accepted=0;
 auto consider=[&](const G&g){++residual;if(Match(g,g.edges(),nullptr).run())return;++accepted;targets.insert(canon(g));};
 int count=0;for(const G&g:K[18]){E e=g.edges();Blocks block{};
  if(!bridgefilter(g,e,block))Match(g,e,&block).run();
  for(int i=0;i<int(e.size());i++)EACH(j,(b(i)-1)&~block[i])consider(ins2(g,e[i],e[j]));
  if(++count%10000==0)cout<<"parents "<<count<<" residual "<<residual<<" targets "<<targets.size()<<endl;
 }
 for(const G&g:K[16]){auto e=g.edges();Blocks block{};if(bridgefilter(g,e,block)||Match(g,e,nullptr).run())continue;for(auto [u,v]:e)consider(diamond(g,u,v));}
 cout<<"bridgeless class-II K20 "<<targets.size()<<" residual constructions "<<residual<<" accepted with repeats "<<accepted<<endl;
 long long bin[4]{},labeled[4]{};int graphs=0;
 for(const string&s:targets){G g=decode(s);auto e=g.edges();Blocks f{};assert(!bridgefilter(g,e,f)&&!Match(g,e,nullptr).run());
  set<string> done;for(auto [i,j]:e){G h=ins(g,i,j);string key=canon(h);if(!done.insert(key).second)continue;
   int p=g.n,parent=h.n++;h.add(p,parent);NAE solver(h);int state=0;U masks[2]{};
   for(int k=0;k<2;k++){U m=masks[k]=solver.solve(p,k,-1);if(!m)continue;assert((m&b(parent))&&bool(m&b(p))==bool(k)&&2*(pc(m)-1)-parent==-1);for(int v=0;v<parent;v++)assert(pc(h.a[v]&(m&b(v)?m:~m))<=1);state|=1<<k;}
   bin[state]++;if(state<3){cout<<"state "<<state<<" kernel "<<s<<" edge "<<i<<","<<j<<" witnesses "<<masks[0]<<","<<masks[1];if(!state)for(int k=0;k<2;k++){cout<<(k?" S":" O");for(int d=-parent;d<=parent;d+=2)if(solver.solve(p,k,d))cout<<","<<d;}cout<<endl;}
  }
  ++graphs;
 }
 cout<<"bridgeless noncolorable kernels "<<graphs<<" orbit counts [neither,L only,R only,both]";for(auto x:bin)cout<<" "<<x;cout<<endl;
}
'''
with tempfile.TemporaryDirectory(dir=".") as d:
    p=Path(d)
    (p/"c.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-mpopcnt","c.cpp","-o","c"],cwd=p,check=True)
    t=time.monotonic()
    subprocess.run(["./c"],cwd=p,check=True)
    print("seconds:",round(time.monotonic()-t,2))
```
