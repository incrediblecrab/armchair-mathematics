```python
import itertools as I, subprocess, tempfile, shutil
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
            rows.append((word<<32)|sum(int(m[z-1]>0)<<i for i,z in enumerate(zs)))
            s.add_clause([-m[z-1] for z in zs])
assert len(rows)==len(set(rows))==548
geom=[min(3,len(N[v]))*256+sum(1<<j for j,u in enumerate(B) if u in N[v]) for v in B]
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;using V=vector<U>;using G=vector<int>;using P=array<int,8>;
int cap[16],limitW;
uint16_t wm[24][65536],mm[24][65536];
unsigned char lut[9][65536][7];
int pc(int x){return __builtin_popcount(unsigned(x));}
void init(){
 for(int i=0;i<16;i++)cap[i]=pc(i)>=3?15:i;
 array<int,4> p={0,1,2,3};int t=0;
 do{int b[16]={};
  for(int m=0;m<16;m++)for(int j=0;j<4;j++)if(m>>j&1)b[m]|=1<<p[j];
  for(int x=0;x<65536;x++){int y=0,z=0;
   for(int j=0;j<8;j++)y|=p[x>>(2*j)&3]<<(2*j);
   for(int j=0;j<4;j++)z|=b[x>>(4*j)&15]<<(4*j);
   wm[t][x]=y;mm[t][x]=z;
  }t++;
 }while(next_permutation(p.begin(),p.end()));
 for(int n=3;n<=8;n++)for(int x=0;x<(1<<(2*n));x++){
  int a[4]={-1,-1,-1,-1},k=0,y=0;
  for(int j=0;j<n;j++){int c=x>>(2*j)&3;if(a[c]<0)a[c]=k++;y|=a[c]<<(2*j);}
  auto q=lut[n][x];for(int i=0;i<24;i++)if((wm[i][x]&((1<<(2*n))-1))==y)q[++q[0]]=i;
 }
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
 sort(v.begin(),v.end(),greater<U>());v.erase(unique(v.begin(),v.end()),v.end());
 V t;uint32_t prev=~0u;size_t start=0;
 for(U x:v){uint32_t w=x>>32;if(w!=prev){start=t.size();prev=w;}
  bool hit=false;for(size_t j=start;j<t.size();j++)if((x&t[j])==x){hit=true;break;}
  if(!hit)t.push_back(x);
 }reverse(t.begin(),t.end());return t;
}
struct Rel{V a;int words=0;array<uint64_t,4> filter{};};
Rel rel(V a){Rel r;r.a=move(a);uint32_t prev=~0u;
 for(U x:r.a){uint32_t w=x>>32;if(w!=prev){r.words++;prev=w;uint32_t h=w*2654435761u>>24;r.filter[h>>6]|=1ull<<(h&63);}}
 return r;
}
bool covered(const Rel&a,const Rel&b){
 if(a.words>b.words)return false;
 for(int k=0;k<4;k++)if(a.filter[k]&~b.filter[k])return false;
 size_t j=0;
 for(U x:a.a){U w=x>>32;while(j<b.a.size()&&(b.a[j]>>32)<w)j++;
  bool ok=false;for(size_t k=j;k<b.a.size()&&(b.a[k]>>32)==w;k++)if((x&b.a[k])==x){ok=true;break;}
  if(!ok)return false;
 }return true;
}
pair<G,P> cg(const G&g){G best;P use{};int n=g.size();
 for(int i=0;i<n;i++)for(int d:{1,-1}){P p=ord(n,i,d);G h=perm(g,p);
  if(best.empty()||h<best){best=h;use=p;}}return {best,use};
}
V transform(const V&v,int n,P p){V t;for(U x:v)emit(t,perm(x,n,p),n);return maximal(t);}
int passes(const V&v,const G&g){
 int k=0;for(U r:v){bool b=true;for(int i=0;i<(int)g.size()&&b;i++)b=pc(m(r,i))>=(g[i]>>8);k+=b;}return k;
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
V step(const V&v,const G&g,bool add,bool tip){
 int n=g.size(),nn=n+(add?1:-1);V t;
 for(U r:v){U tail=0;int a=c(r,0),b=c(r,1),ma=m(r,0),mb=m(r,1);
  if(add){
   for(int i=2;i<n;i++)tail|=put(c(r,i),m(r,i),i+1);
   for(int z=0;z<4;z++){if(tip&&(a==b||b==z||z==a))continue;
    for(int u=0;u<(tip?4:1);u++){int bit=tip?(1<<u):0,extra=bit|(1<<z);
     emit(t,tail|put(a,cap[ma|extra],0)|put(z,cap[(1<<a)|(1<<b)|bit],1)|put(b,cap[mb|extra],2),nn);}}
  }else{
   int z=c(r,2),mz=m(r,2);if(tip&&(a==b||b==z||z==a))continue;
   for(int i=3;i<n;i++)tail|=put(c(r,i),m(r,i),i-1);
   for(int u=0;u<(tip?4:1);u++){int bit=tip?(1<<u):0;
    if(pc(mb|bit)<min(3,(g[1]>>8)+int(tip)))continue;
    emit(t,tail|put(a,cap[ma|(1<<z)|bit],0)|put(z,cap[mz|(1<<a)|bit],1),nn);}
  }}return maximal(t);
}
struct Node{G g;vector<Rel> sym;vector<int>b;int nv,dep;string path;bool live=true;};
using Ptr=shared_ptr<Node>;
map<G,vector<Ptr>> buckets;
deque<Ptr> queue_;
long long tried=0,skip=0,retired=0,expanded=0,accepted=0,liveRows=0;
int minpass=1000000;string tight;
void insert(G g,V a,vector<int>b,int nv,int dep,string path){
 int n=g.size();auto [h,p]=cg(g);V t=transform(a,n,p); Rel r=rel(move(t));
 int good=passes(r.a,h);
 if(!good){cout<<"HIT "<<path<<endl;exit(0);}
 if(good<minpass){minpass=good;tight=path;}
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
  if(!seen)s->sym.push_back(rel(move(v)));
 }
 s->nv=nv;s->dep=dep;s->path=move(path);for(auto&u:s->sym)liveRows+=u.a.size();
 bucket.push_back(s);queue_.push_back(s);accepted++;
}
int main(int argc,char**argv){
 init();limitW=atoi(argv[1]);int seconds=atoi(argv[2]);
 G g(6);for(int&x:g)cin>>x;int k;cin>>k;V v(k);for(U&x:v)cin>>x;
 insert(g,maximal(v),{0,12,11,5,15,16},25,0,"");
 auto t0=chrono::steady_clock::now();int depth=-1;
 cout<<"width "<<limitW<<" root maximal rows "<<queue_[0]->sym[0].a.size()<<endl;
 while(!queue_.empty()){
  Ptr s=queue_.front();queue_.pop_front();if(!s->live)continue;
  if(s->dep!=depth){depth=s->dep;cout<<"depth "<<depth<<" cumul expanded "<<expanded<<" tested "<<tried
   <<" subsumed "<<skip<<" retired "<<retired<<" live "<<accepted-retired<<" stored rows "<<liveRows<<" minpass "<<minpass<<endl;}
  if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>seconds||liveRows>13500000){
   cout<<"STOP partial depth "<<depth<<" expanded "<<expanded<<" tested "<<tried<<" minpass "<<minpass<<" example "<<tight<<endl;return 0;}
  int n=s->g.size();auto a=s->sym[0].a;expanded++;
  for(int j=0;j<n;j++){P rot=ord(n,j,1);G g=perm(s->g,rot);V t;for(U r:a)t.push_back(perm(r,n,rot));
   vector<int> old;for(int i=0;i<n;i++)old.push_back(s->b[rot[i]]);
   for(bool add:{false,true}){
    if(add?n>=limitW:(n<4||(g[0]&4)))continue;
    for(bool tip:{false,true}){tried++;G h=after(g,add,tip);V rows=step(t,g,add,tip);
     auto b=old;int nv=s->nv,z=add?nv++:b[2];
     string path=s->path+" ["+to_string(b[0])+","+to_string(b[1])+","+to_string(z)+(tip?";tip="+to_string(nv++):";bare")+"]";
     if(add)b.insert(b.begin()+1,z);else b.erase(b.begin()+1);
     insert(move(h),move(rows),move(b),nv,s->dep+1,move(path));
    }
   }
  }
 }
 cout<<"FIXPOINT width "<<limitW<<" expanded "<<expanded<<" tested "<<tried<<" accepted "<<accepted
     <<" retired "<<retired<<" live "<<accepted-retired<<" geometries "<<buckets.size()<<" minpass "<<minpass<<" example "<<tight<<endl;
}
'''
seed=' '.join(map(str,[*geom,len(rows),*rows]))
with tempfile.TemporaryDirectory() as d:
    p=Path(d); (p/'exp.cpp').write_text(cpp)
    subprocess.run([shutil.which('g++') or 'clang++','-O3','-std=c++17','exp.cpp','-o','exp'],cwd=d,check=True)
    for width,seconds in [(6,20),(7,40),(8,210)]:
        subprocess.run([str(p/'exp'),str(width),str(seconds)],input=seed,text=True,check=True)
```
