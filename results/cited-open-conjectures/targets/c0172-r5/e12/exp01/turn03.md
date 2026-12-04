```python
import itertools as I, json, shutil, subprocess, tempfile
from pathlib import Path
from pysat.solvers import Solver
import networkx as nx

B = (0,12,11,5,15,16)
rim = (0,1,2,3,4,10,9,8,7,6,5,11,12)
G = nx.Graph()
for side, holes in enumerate(({1,4,9,12},{9})):
    f = lambda v: v+4*int(side and v>=10)
    for i,v in enumerate(rim):
        a,b = rim[i-1],rim[(i+1)%13]
        G.add_edge(f(v),f(b))
        G.add_edge(f(a),f(b)) if v in holes else G.add_edge(f(v),f(13))
for v in (4,10,9,14): G.add_edge(v,18)
for v,tri in enumerate(((3,4,10),(3,10,13),(0,16,17),(5,15,17),(8,9,14),(8,14,17)),19):
    G.add_edges_from((v,u) for u in tri)
C=range(4)
x=lambda v,c: 1+4*v+c
cla=[]
for v in G:
    cla.append([x(v,c) for c in C])
    cla.extend([-x(v,a),-x(v,b)] for a,b in I.combinations(C,2))
    if v not in B:
        for t in I.combinations(C,min(3,G.degree(v))-1):
            cla.append([x(u,c) for u in G[v] for c in C if c not in t])
zlist=[]
new=I.count(101).__next__
for v in B:
    y=[new() for _ in C]; s=new(); z=[new() for _ in C]; zlist+=z
    for c in C:
        ns=[x(u,c) for u in G[v]]
        cla.append([-y[c]]+ns)
        cla.extend([-u,y[c]] for u in ns)
        cla.extend(([-y[c],z[c]],[-s,z[c]],[-z[c],s,y[c]]))
    cla.extend([-y[a],-y[b],-y[c],s] for a,b,c in I.combinations(C,3))
    cla.extend([-s,y[a],y[b]] for a,b in I.combinations(C,2))
rows=[]
for w in I.product(C, repeat=6):
    if w[0] or any(w[i]>max(w[:i])+1 for i in range(1,6)): continue
    word=sum(c<<(2*i) for i,c in enumerate(w))
    with Solver(name='g4',bootstrap_with=cla+[[x(v,c)] for v,c in zip(B,w)]) as s:
        while s.solve():
            m=s.get_model()
            bits=[m[z-1]>0 for z in zlist]
            rows.append((word<<32)|sum(int(b)<<i for i,b in enumerate(bits)))
            s.add_clause([-m[z-1] for z in zlist])
assert len(rows)==548 and len(set(rows))==548
geom=[min(3,G.degree(v))*256+sum(1<<j for j,u in enumerate(B) if u in G[v]) for v in B]
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t; using V=vector<U>; using G=vector<int>; using S=pair<G,V>;
using P=array<int,8>;
unsigned short wm[24][65536],mm[24][65536];
unsigned char lut[9][65536][7],cap[16];
int pc(int x){return __builtin_popcount(unsigned(x));}
void init(){
 for(int m=0;m<16;m++)cap[m]=pc(m)>=3?15:m;
 array<int,4> p={0,1,2,3};int t=0;
 do{
  int b[16]={};
  for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)b[m]|=1<<p[j];
  for(int x=0;x<65536;x++){
   int y=0,z=0;
   for(int j=0;j<8;j++)y|=p[(x>>(2*j))&3]<<(2*j);
   for(int j=0;j<4;j++)z|=b[(x>>(4*j))&15]<<(4*j);
   wm[t][x]=y;mm[t][x]=z;
  }t++;
 }while(next_permutation(p.begin(),p.end()));
 for(int n=3;n<=8;n++)for(int x=0;x<(1<<(2*n));x++){
  int a[4]={-1,-1,-1,-1},k=0,y=0;
  for(int j=0;j<n;j++){int c=x>>(2*j)&3;if(a[c]<0)a[c]=k++;y|=a[c]<<(2*j);}
  auto q=lut[n][x];for(int i=0;i<24;i++)if((wm[i][x]&((1<<(2*n))-1))==y)q[++q[0]]=i;
 }
}
U norm(U x,int n){
 int w=x>>32; auto q=lut[n][w];U best=~U(0);
 for(int j=1;j<=q[0];j++){int t=q[j];
  U y=(U(wm[t][w]&((1<<(2*n))-1))<<32)|(U(mm[t][(x>>16)&65535])<<16)|mm[t][x&65535];
  best=min(best,y);
 }return best;
}
int c(U x,int i){return (x>>(32+2*i))&3;}
int m(U x,int i){return (x>>(4*i))&15;}
U put(int a,int b,int i){return (U(a)<<(32+2*i))|(U(b)<<(4*i));}
P ord(int n,int i,int d){P p{};for(int j=0;j<n;j++)p[j]=(i+n+d*j)%n;return p;}
G perm(const G&g,P p){int n=g.size();G h(n);
 for(int j=0;j<n;j++){h[j]=g[p[j]]&768;for(int k=0;k<n;k++)h[j]|=((g[p[j]]>>p[k])&1)<<k;}return h;}
U perm(U x,int n,P p){U y=0;for(int j=0;j<n;j++)y|=put(c(x,p[j]),m(x,p[j]),j);return y;}
S canon(const G&g,const V&v,P &used){
 int n=g.size();G best;vector<P> perms;
 for(int i=0;i<n;i++)for(int d:{1,-1}){P p=ord(n,i,d);G h=perm(g,p);
  if(best.empty()||h<best){best=h;perms.clear();}if(h==best)perms.push_back(p);}
 V res;bool first=true;
 for(P p:perms){V t;t.reserve(v.size());for(U x:v)t.push_back(norm(perm(x,n,p),n));
  sort(t.begin(),t.end());t.erase(unique(t.begin(),t.end()),t.end());
  if(first||t<res){res.swap(t);used=p;first=false;}}
 return {move(best),move(res)};
}
int passing(const S&s){
 int k=0;for(U r:s.second){bool b=true;
  for(int i=0;i<(int)s.first.size()&&b;i++)b=pc(m(r,i))>=(s.first[i]>>8);
  k+=b;}return k;
}
G after(const G&g,bool add,bool tip){
 int n=g.size(),nn=n+(add?1:-1);G h(nn);
 auto ix=[=](int j){return add?(j==1?-1:j-(j>1)):j+(j>=1);};
 for(int j=0;j<nn;j++){int a=ix(j);
  h[j]=256*(a<0?2+tip:min(3,(g[a]>>8)+(a==0||a==(add?1:2))*(1+tip)));
  for(int k=0;k<nn;k++){int b=ix(k);bool e=a>=0&&b>=0&&(g[a]>>b&1);
   if(add)e|=(a==-1&&(b==0||b==1))||(b==-1&&(a==0||a==1));
   else e|=(a==0&&b==2)||(b==0&&a==2);
   h[j]|=int(e)<<k;
  }}return h;
}
S step(const S&s,P p,const G&g,bool add,bool tip,P&used){
 int n=g.size();G h=after(g,add,tip); V v;
 for(U raw:s.second){U r=perm(raw,n,p),tail=0;int a=c(r,0),b=c(r,1),ma=m(r,0),mb=m(r,1);
  if(add){
   for(int i=2;i<n;i++)tail|=put(c(r,i),m(r,i),i+1);
   for(int z=0;z<4;z++){if(tip&&(a==b||b==z||z==a))continue;
    for(int t=0;t<(tip?4:1);t++){int bit=tip?(1<<t):0,extra=bit|(1<<z);
     v.push_back(tail|put(a,cap[ma|extra],0)|put(z,cap[(1<<a)|(1<<b)|bit],1)|put(b,cap[mb|extra],2));}}
  }else{
   int z=c(r,2),mz=m(r,2);if(tip&&(a==b||b==z||z==a))continue;
   for(int i=3;i<n;i++)tail|=put(c(r,i),m(r,i),i-1);
   for(int t=0;t<(tip?4:1);t++){int bit=tip?(1<<t):0;
    if(pc(mb|bit)<min(3,(g[1]>>8)+int(tip)))continue;
    v.push_back(tail|put(a,cap[ma|(1<<z)|bit],0)|put(z,cap[mz|(1<<a)|bit],1));}
  }}
 return canon(h,v,used);
}
struct Rep {vector<int> b; int nv; string path;};
int main(){
 init();G g(6);for(int&x:g)cin>>x;int k;cin>>k;V v(k);for(U&x:v)cin>>x;
 P p;S rt=canon(g,v,p);int orig[]={0,12,11,5,15,16};Rep root{{},25,""};
 for(int i=0;i<6;i++)root.b.push_back(orig[p[i]]);
 map<S,Rep> all;auto it=all.emplace(move(rt),root).first;
 using It=decltype(it);vector<It> layer={it};
 for(int dep=0;dep<=3;dep++){
  uint64_t rows=0;int lo=1000000000,hi=0,mn=1000000000;map<int,int> lens;
  for(It i:layer){int k=i->first.second.size(),q=passing(i->first);
   if(!q){cout<<"HIT "<<i->second.path<<endl;return 0;}
   rows+=k;lo=min(lo,k);hi=max(hi,k);mn=min(mn,q);lens[i->first.first.size()]++;}
  cout<<"depth "<<dep<<" states "<<layer.size()<<" rows "<<rows<<" range "<<lo<<" "<<hi<<" minpass "<<mn<<" sizes";
  for(auto [n,count]:lens)cout<<" "<<n<<":"<<count;cout<<endl;
  if(dep==3)break;
  vector<It> nxt;uint64_t moves=0;
  for(It it:layer){const auto&s=it->first;auto&r=it->second;int n=r.b.size();
   for(int j=0;j<n;j++){P rot=ord(n,j,1);G g=perm(s.first,rot);
    for(bool add:{false,true}){
     if(add?n>=8:(n<4||(g[0]&4)))continue;
     for(bool tip:{false,true}){moves++;P p;S child=step(s,rot,g,add,tip,p);
      auto [jt,fresh]=all.try_emplace(move(child));if(!fresh)continue;
      vector<int>b;for(int i=0;i<n;i++)b.push_back(r.b[rot[i]]);
      int nv=r.nv,a=b[0],z=add?nv++:b[2],bb=b[1];
      string path=r.path+" ["+to_string(a)+","+to_string(bb)+","+to_string(z)+(tip?";tip="+to_string(nv++):";bare")+"]";
      if(add)b.insert(b.begin()+1,z);else b.erase(b.begin()+1);
      vector<int> out;for(int i=0;i<(int)b.size();i++)out.push_back(b[p[i]]);
      jt->second={move(out),nv,move(path)};nxt.push_back(jt);
     }
    }
   }
  }cout<<"legal outgoing transitions "<<moves<<endl;layer.swap(nxt);
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/'exp.cpp').write_text(cpp)
    subprocess.run([shutil.which('g++') or 'clang++','-O3','-std=c++17','exp.cpp','-o','exp'],cwd=d,check=True)
    subprocess.run([str(p/'exp')],input=' '.join(map(str,[*geom,len(rows),*rows])),text=True,check=True)
```
