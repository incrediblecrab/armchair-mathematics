```python
import itertools as I, tempfile, subprocess, shutil
from pathlib import Path
from pysat.solvers import Solver

B=(0,12,11,5,15,16)
N=[set() for _ in range(25)]
def edge(a,b):
    N[a].add(b); N[b].add(a)
rim=(0,1,2,3,4,10,9,8,7,6,5,11,12)
for side,holes in enumerate(({1,4,9,12},{9})):
    f=lambda v:v+4*int(side and v>=10)
    for i,v in enumerate(rim):
        a,b=rim[i-1],rim[(i+1)%13]
        edge(f(v),f(b))
        if v in holes: edge(f(a),f(b))
        else: edge(f(v),f(13))
for v in (4,10,9,14): edge(18,v)
for v,tri in enumerate(((3,4,10),(3,10,13),(0,16,17),(5,15,17),(8,9,14),(8,14,17)),19):
    for u in tri: edge(v,u)
C=range(4); x=lambda v,c:1+4*v+c
cla=[]
for v,ns in enumerate(N):
    cla.append([x(v,c) for c in C])
    cla.extend([-x(v,a),-x(v,b)] for a,b in I.combinations(C,2))
    if v not in B:
        for t in I.combinations(C,min(3,len(ns))-1):
            cla.append([x(u,c) for u in ns for c in C if c not in t])
zs=[]; new=I.count(101).__next__
for v in B:
    y=[new() for _ in C]; s=new(); z=[new() for _ in C]; zs+=z
    for c in C:
        ns=[x(u,c) for u in N[v]]
        cla.append([-y[c]]+ns); cla.extend([-u,y[c]] for u in ns)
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
            rows.append((word<<32)|sum(1<<j for j,z in enumerate(zs) if m[z-1]>0))
            s.add_clause([-m[z-1] for z in zs])
assert len(rows)==len(set(rows))==548
geom=[min(3,len(N[v]))*256+sum(1<<j for j,u in enumerate(B) if u in N[v]) for v in B]
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <queue>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;using V=vector<U>;using G=vector<int>;using P=array<int,8>;
int cap[16],id[8][16384];
uint16_t wm[24][16384],mm[24][65536];
unsigned char lut[8][16384][7];
int pc(int x){return __builtin_popcount(unsigned(x));}
void init(){
 for(int i=0;i<16;i++)cap[i]=pc(i)>=3?15:i;
 array<int,4> p={0,1,2,3};int t=0;
 do{int b[16]={};
  for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)b[m]|=1<<p[j];
  for(int x=0;x<65536;x++){int z=0;
   for(int j=0;j<4;j++)z|=b[x>>(4*j)&15]<<(4*j);mm[t][x]=z;
   if(x<16384){int y=0;for(int j=0;j<7;j++)y|=p[x>>(2*j)&3]<<(2*j);wm[t][x]=y;}
  }t++;
 }while(next_permutation(p.begin(),p.end()));
 for(int n=3;n<=7;n++){int ct=0;for(int x=0;x<(1<<(2*n));x++){
  int a[4]={-1,-1,-1,-1},k=0,y=0;
  for(int j=0;j<n;j++){int c=x>>(2*j)&3;if(a[c]<0)a[c]=k++;y|=a[c]<<(2*j);}
  if(y==x)id[n][x]=ct++;
  auto q=lut[n][x];for(int i=0;i<24;i++)if((wm[i][x]&((1<<(2*n))-1))==y)q[++q[0]]=i;
 }assert(ct<=768);}
}
void emit(V&v,U x,int n){int w=x>>32;auto q=lut[n][w];
 U a=U(wm[q[1]][w]&((1<<(2*n))-1))<<32;
 for(int j=1;j<=q[0];j++){int t=q[j];v.push_back(a|(U(mm[t][(x>>16)&65535])<<16)|mm[t][x&65535]);}
}
int c(U x,int i){return (x>>(32+2*i))&3;}
int m(U x,int i){return (x>>(4*i))&15;}
U put(int a,int b,int i){return (U(a)<<(32+2*i))|(U(b)<<(4*i));}
P ord(int n,int i,int d){P p{};for(int j=0;j<n;j++)p[j]=(i+n+d*j)%n;return p;}
G perm(const G&g,P p){int n=g.size();G h(n);
 for(int j=0;j<n;j++){h[j]=g[p[j]]&768;for(int k=0;k<n;k++)h[j]|=((g[p[j]]>>p[k])&1)<<k;}return h;}
U perm(U x,int n,P p){U y=0;for(int j=0;j<n;j++)y|=put(c(x,p[j]),m(x,p[j]),j);return y;}
V maximal(V&v){
 sort(v.begin(),v.end(),greater<U>());V t;uint32_t prev=~0u;size_t start=0;U last=~U(0);
 for(U x:v){if(x==last)continue;last=x;uint32_t w=x>>32;if(w!=prev){start=t.size();prev=w;}
  bool hit=false;for(size_t j=start;j<t.size();j++)if((x&t[j])==x){hit=true;break;}
  if(!hit)t.push_back(x);
 }reverse(t.begin(),t.end());return t;
}
struct Rel{V a;int words=0,passed=0;array<U,12> trace{},full{};};
Rel rel(V a,const G&g){Rel r;r.a=move(a);int n=g.size();unsigned all=(1u<<(4*n))-1,prev=~0u;
 for(U x:r.a){unsigned w=x>>32;int j=id[n][w];
  if(w!=prev){r.words++;prev=w;r.trace[j>>6]|=1ull<<(j&63);}
  if((x&all)==all)r.full[j>>6]|=1ull<<(j&63);
  bool ok=true;for(int i=0;i<n&&ok;i++)ok=pc(m(x,i))>=(g[i]>>8);r.passed+=ok;
 }return r;
}
bool covered(const Rel&a,const Rel&b){
 if(a.words>b.words)return false;
 for(int k=0;k<12;k++)if((a.trace[k]&~b.trace[k])||(a.full[k]&~b.full[k]))return false;
 size_t j=0;for(U x:a.a){U w=x>>32;while((b.a[j]>>32)<w)j++;
  bool ok=false;for(size_t k=j;k<b.a.size()&&(b.a[k]>>32)==w;k++)if((x&b.a[k])==x){ok=true;break;}
  if(!ok)return false;
 }return true;
}
pair<G,P> cg(const G&g){
 static map<G,pair<G,P>> cache;auto it=cache.find(g);if(it!=cache.end())return it->second;
 G best;P use{};int n=g.size();
 for(int i=0;i<n;i++)for(int d:{1,-1}){P p=ord(n,i,d);G h=perm(g,p);
  if(best.empty()||h<best){best=h;use=p;}}return cache[g]={best,use};
}
V transform(const V&v,int n,P p){V t;t.reserve(v.size());for(U x:v)emit(t,perm(x,n,p),n);return maximal(t);}
// 0: swallow b. 1: grow on ab. 2: grow on bc then swallow b, replacing it by z.
// At a 7->8->7 peak, either this replacement occurs (possibly reflected),
// or the shrink commutes before the growth. The new corner itself has an old closing chord.
G after(const G&g,int op,int flags){
 int n=g.size(),nn=n+(op==1)-(op==0);G h(nn);
 auto ix=[=](int j){return op==1?(j==1?-1:j-(j>1)):op==0?j+(j>=1):(j==1?-1:j);};
 for(int j=0;j<nn;j++){int a=ix(j);
  h[j]=256*(a<0?(op==2?3:2+!!flags):min(3,(g[a]>>8)+(a==0||a==(op==1?1:2))));
  for(int k=0;k<nn;k++){int b=ix(k);bool e=a>=0&&b>=0&&(g[a]>>b&1);
   if(op==0)e|=(a==0&&b==2)||(b==0&&a==2);
   else{int end=op==1?1:2;e|=(a==-1&&(b==0||b==end))||(b==-1&&(a==0||a==end));}
   h[j]|=int(e)<<k;
  }}return h;
}
V step(const V&v,const G&g,int op,int flags){
 int n=g.size();V out;out.reserve(v.size()*(op==0?1:4));
 for(U r:v){U tail=0;int a=c(r,0),b=c(r,1),ma=m(r,0),mb=m(r,1);
  if(op==1){
   for(int i=2;i<n;i++)tail|=put(c(r,i),m(r,i),i+1);
   for(int z=0;z<4;z++){if(flags&&(a==b||b==z||z==a))continue;
    out.push_back(tail|put(a,flags?15:cap[ma|(1<<z)],0)|put(z,flags?15:(1<<a)|(1<<b),1)|put(b,flags?15:cap[mb|(1<<z)],2));}
  }else if(op==0){
   int z=c(r,2),mz=m(r,2);if(flags?(a==b||b==z||z==a):(pc(mb)<(g[1]>>8)))continue;
   for(int i=3;i<n;i++)tail|=put(c(r,i),m(r,i),i-1);
   out.push_back(tail|put(a,flags?15:cap[ma|(1<<z)],0)|put(z,flags?15:cap[mz|(1<<a)],1));
  }else{
   int d=c(r,2),md=m(r,2);for(int i=3;i<n;i++)tail|=put(c(r,i),m(r,i),i);
   for(int z=0;z<4;z++){
    if((flags&1)&&(a==b||b==z||a==z))continue;
    if((flags&2)&&(d==b||b==z||d==z))continue;
    if(!flags&&pc(mb|(1<<z))<3)continue;
    out.push_back(tail|put(a,(flags&1)?15:cap[ma|(1<<z)],0)|
      put(z,flags?15:cap[(1<<a)|(1<<b)|(1<<d)],1)|put(d,(flags&2)?15:cap[md|(1<<z)],2));
   }
  }}return out;
}
bool terminalGrow(const V&v,const G&g,bool tip){
 for(U r:v){if(c(r,0)==c(r,1))continue;bool good=true;
  for(int i=2;i<7&&good;i++)good=pc(m(r,i))>=(g[i]>>8);if(!good)continue;
  if(tip)return true;
  for(int z=0;z<4;z++)if(pc(m(r,0)|(1<<z))>=3&&pc(m(r,1)|(1<<z))>=3)return true;
 }return false;
}
struct Node{G g;vector<Rel> sym;vector<int>b;int nv,dep;string path;bool live=true;};
using Ptr=shared_ptr<Node>;
map<G,vector<Ptr>> buckets;
using Q=tuple<int,int,Ptr>;priority_queue<Q,vector<Q>,greater<Q>> todo;
long long tested[3]={},terminalCount=0,skip=0,retired=0,expanded=0,accepted=0,liveRows=0;
int minpass=1000000,maxdep=0;
void stats(string label){cout<<label<<" exp "<<expanded<<" transitions "<<tested[0]<<"/"<<tested[1]<<"/"<<tested[2]
 <<" width8 ends "<<terminalCount<<" subsumed "<<skip<<" retired "<<retired<<" live "<<accepted-retired<<" geometries "<<buckets.size()
 <<" stored "<<liveRows<<" minpass "<<minpass<<" max basic depth "<<maxdep<<endl;}
void insert(G g,V a,vector<int>b,int nv,int dep,string path){
 int n=g.size();auto [h,p]=cg(g);Rel r=rel(transform(a,n,p),h);
 if(!r.passed){cout<<"HIT "<<path<<endl;exit(0);}minpass=min(minpass,r.passed);
 auto &bucket=buckets[h];
 for(auto &s:bucket)for(auto &u:s->sym)if(covered(u,r)){skip++;return;}
 for(size_t j=0;j<bucket.size();){auto s=bucket[j];bool del=false;
  for(auto &u:s->sym)if(covered(r,u)){del=true;break;}
  if(del){s->live=false;for(auto &u:s->sym)liveRows-=u.a.size();s->sym.clear();
   bucket[j]=bucket.back();bucket.pop_back();retired++;
  }else j++;}
 Ptr s=make_shared<Node>();s->g=h;s->sym.push_back(move(r));
 for(int i=0;i<n;i++)s->b.push_back(b[p[i]]);
 for(int i=0;i<n;i++)for(int d:{1,-1}){if(!i&&d==1)continue;P q=ord(n,i,d);
  if(perm(h,q)!=h)continue;V v=transform(s->sym[0].a,n,q);bool seen=false;
  for(auto &u:s->sym)if(u.a==v){seen=true;break;}
  if(!seen)s->sym.push_back(rel(move(v),h));
 }
 s->nv=nv;s->dep=dep;s->path=move(path);for(auto&u:s->sym)liveRows+=u.a.size();
 bucket.push_back(s);accepted++;maxdep=max(maxdep,dep);
 int score=s->sym[0].words*(1<<(7-n));
 todo.emplace(score,accepted,s);
}
int main(){
 init();G g(6);for(int&x:g)cin>>x;int k;cin>>k;V v(k);for(U&x:v)cin>>x;
 insert(g,v,{0,12,11,5,15,16},25,0,"");
 auto t0=chrono::steady_clock::now();int report=25;
 while(!todo.empty()){
  auto [score,idx,s]=todo.top();todo.pop();if(!s->live)continue;
  double elapsed=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
  if(elapsed>report){stats(to_string(int(elapsed))+"s");report+=25;}
  if(elapsed>270||liveRows>32000000){stats("PARTIAL");return 0;}
  int n=s->g.size();auto a=s->sym[0].a;expanded++;
  for(int j=0;j<n&&s->live;j++){P rot=ord(n,j,1);G g=perm(s->g,rot);V t;for(U r:a)t.push_back(perm(r,n,rot));
   vector<int> old;for(int i=0;i<n;i++)old.push_back(s->b[rot[i]]);
   if(n==7)for(bool tip:{false,true}){terminalCount++;
    if(!terminalGrow(t,g,tip)){cout<<"HIT "<<s->path<<" grow "<<old[0]<<" "<<old[1]<<" tipped="<<tip<<endl;return 0;}}
   for(int op:{0,1,2}){
    if(op==0&&(n==3||(g[0]&4)))continue;if(op==1&&n==7)continue;if(op==2&&n!=7)continue;
    for(int flags=0;flags<(op==2?4:2)&&s->live;flags++){tested[op]++;G h=after(g,op,flags);V rows=step(t,g,op,flags);
     auto b=old;int nv=s->nv;string path=s->path;
     auto face=[&](int a,int b,int c,bool tip){path+=" ["+to_string(a)+","+to_string(b)+","+to_string(c)+(tip?";tip="+to_string(nv++):";bare")+"]";};
     if(op==0){face(b[0],b[1],b[2],flags);b.erase(b.begin()+1);}
     if(op==1){int z=nv++;face(b[0],b[1],z,flags);b.insert(b.begin()+1,z);}
     if(op==2){int z=nv++;face(b[1],b[2],z,flags&2);face(b[0],b[1],z,flags&1);b[1]=z;}
     insert(move(h),move(rows),move(b),nv,s->dep+1+(op==2),move(path));
    }
   }
  }
 }
 stats("FIXPOINT width 8");
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d); (p/'exp.cpp').write_text(cpp)
    subprocess.run([shutil.which('g++') or 'clang++','-O3','-march=native','-std=c++17','exp.cpp','-o','exp'],cwd=d,check=True)
    subprocess.run([str(p/'exp')],input=' '.join(map(str,[*geom,len(rows),*rows])),text=True,check=True)
```
