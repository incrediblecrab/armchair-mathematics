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
cla=[]; zs=[]; new=I.count(101).__next__
for v,ns in enumerate(N):
    cla.append([x(v,c) for c in C])
    cla.extend([-x(v,a),-x(v,b)] for a,b in I.combinations(C,2))
    if v not in B:
        for t in I.combinations(C,min(3,len(ns))-1):
            cla.append([x(u,c) for u in ns for c in C if c not in t])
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
int band,seconds_,cap[16],id[8][16384],revw[8][768],nwords[8];
uint32_t upper[8][128][768];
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
 for(int n=3;n<=7;n++)for(int x=0;x<(1<<(2*n));x++){
  int a[4]={-1,-1,-1,-1},k=0,y=0;
  for(int j=0;j<n;j++){int c=x>>(2*j)&3;if(a[c]<0)a[c]=k++;y|=a[c]<<(2*j);}
  if(y==x){int j=nwords[n]++;assert(j<768);id[n][x]=j;revw[n][j]=x;
   for(int d=0;d<(1<<n);d++){unsigned z=0;
    for(int i=0;i<n;i++){int l=x>>(2*((i+n-1)%n))&3,r=x>>(2*((i+1)%n))&3;
     z|=((d>>i&1)?((1u<<l)|(1u<<r)):15u)<<(4*i);}
    upper[n][d][j]=z;
   }}
  auto q=lut[n][x];for(int i=0;i<24;i++)if((wm[i][x]&((1<<(2*n))-1))==y)q[++q[0]]=i;
 }
}
int col(U r,int i){return (r>>(32+2*i))&3;}
int mask(U r,int i){return (r>>(4*i))&15;}
U put(int a,int b,int i){return (U(a)<<(32+2*i))|(U(b)<<(4*i));}
P ord(int n,int i,int d){P p{};for(int j=0;j<n;j++)p[j]=(i+n+d*j)%n;return p;}
G perm(const G&g,P p){int n=g.size();G h(n);
 for(int j=0;j<n;j++){h[j]=g[p[j]]&768;for(int k=0;k<n;k++)h[j]|=((g[p[j]]>>p[k])&1)<<k;}return h;}
U perm(U x,int n,P p){U y=0;for(int j=0;j<n;j++)y|=put(col(x,p[j]),mask(x,p[j]),j);return y;}
struct Info{G h;P p;vector<P> aut;int n,d=0;};
void trim(G&g){int n=g.size();
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  int e=abs(i-j);if(min(e,n-e)>band)g[i]&=~(1<<j);
 }}
Info& info(const G&g){
 static map<G,Info> cache;auto [it,fresh]=cache.try_emplace(g);auto &s=it->second;
 if(fresh){int n=s.n=g.size();
  for(int i=0;i<n;i++)for(int d:{1,-1}){P p=ord(n,i,d);G h=perm(g,p);
   if(s.h.empty()||h<s.h)s.h=h,s.p=p;if(h==g&&(i||d==-1))s.aut.push_back(p);}
  for(int i=0;i<n;i++)s.d|=int((g[i]>>8)==2)<<i;
 }return s;
}
struct Rel{
 array<U,12> trace{},top{}; V partial;
 int words=0,passed=0;
 bool operator==(const Rel&b)const{return trace==b.trace&&top==b.top&&partial==b.partial;}
};
Rel pack(const V&a,int n,P p,const G&g,int d){
 V v;v.reserve(a.size());
 for(U x:a){x=perm(x,n,p);int w=x>>32;auto q=lut[n][w];
  U y=U(wm[q[1]][w]&((1<<(2*n))-1))<<32;
  for(int j=1;j<=q[0];j++){int t=q[j];v.push_back(y|(U(mm[t][(x>>16)&65535])<<16)|mm[t][x&65535]);}
 }
 sort(v.begin(),v.end(),greater<U>());Rel r;U last=~U(0);int prev=-1;size_t beg=0;
 for(U x:v){if(x==last)continue;last=x;int w=x>>32,j=id[n][w];U bit=1ull<<(j&63);
  if(w!=prev){beg=r.partial.size();prev=w;r.words++;r.trace[j>>6]|=bit;}
  unsigned mx=upper[n][d][j],m=x;assert((m&mx)==m);
  if(r.top[j>>6]&bit)continue;
  if(m==mx)r.top[j>>6]|=bit;
  else{bool skip=false;for(size_t k=beg;k<r.partial.size();k++)if((x&r.partial[k])==x){skip=true;break;}
   if(skip)continue;r.partial.push_back(x);}
  bool ok=true;for(int i=0;i<n&&ok;i++)ok=pc(mask(x,i))>=(g[i]>>8);
  r.passed+=ok;
 }
 reverse(r.partial.begin(),r.partial.end());r.partial.shrink_to_fit();return r;
}
V unpack(const Rel&r,int n,int d){
 V a=r.partial;a.reserve(a.size()+r.words);
 for(int i=0;i<12;i++)for(U bits=r.top[i];bits;bits&=bits-1){int j=64*i+__builtin_ctzll(bits);
  a.push_back((U(revw[n][j])<<32)|upper[n][d][j]);}
 return a;
}
bool covered(const Rel&a,const Rel&b,int n){
 if(a.words>b.words)return false;
 for(int k=0;k<(nwords[n]+63)/64;k++)if((a.trace[k]&~b.trace[k])||(a.top[k]&~b.top[k]))return false;
 size_t j=0;for(U x:a.partial){int w=x>>32,k=id[n][w];if(b.top[k>>6]>>(k&63)&1)continue;
  while((b.partial[j]>>32)<unsigned(w))j++;bool ok=false;
  for(size_t t=j;t<b.partial.size()&&(b.partial[t]>>32)==unsigned(w);t++)if((x&b.partial[t])==x){ok=true;break;}
  if(!ok)return false;
 }return true;
}
G after(const G&g,int op,int flags){
 int n=g.size(),nn=n+(op==1)-(op==0);G h(nn);
 auto ix=[=](int j){return op==1?(j==1?-1:j-(j>1)):op==0?j+(j>=1):(j==1?-1:j);};
 for(int j=0;j<nn;j++){int a=ix(j);
  h[j]=256*(a<0?(op==2?3:2+!!flags):min(3,(g[a]>>8)+(a==0||a==(op==1?1:2))));
  for(int k=0;k<nn;k++){int b=ix(k);bool e=a>=0&&b>=0&&(g[a]>>b&1);
   if(op==0)e|=(a==0&&b==2)||(b==0&&a==2);
   else{int end=op==1?1:2;e|=(a==-1&&(b==0||b==end))||(b==-1&&(a==0||a==end));}
   h[j]|=int(e)<<k;
  }}trim(h);return h;
}
V step(const V&v,const G&g,int op,int flags){
 int n=g.size();V out;out.reserve(v.size()*(op==0?1:4));
 for(U r:v){U tail=0;int a=col(r,0),b=col(r,1),ma=mask(r,0),mb=mask(r,1);
  if(op==1){
   for(int i=2;i<n;i++)tail|=put(col(r,i),mask(r,i),i+1);
   for(int z=0;z<4;z++){if(flags&&(a==b||b==z||z==a))continue;
    out.push_back(tail|put(a,flags?15:cap[ma|(1<<z)],0)|put(z,flags?15:(1<<a)|(1<<b),1)|put(b,flags?15:cap[mb|(1<<z)],2));}
  }else if(op==0){
   int z=col(r,2),mz=mask(r,2);if(flags?(a==b||b==z||z==a):(pc(mb)<(g[1]>>8)))continue;
   for(int i=3;i<n;i++)tail|=put(col(r,i),mask(r,i),i-1);
   out.push_back(tail|put(a,flags?15:cap[ma|(1<<z)],0)|put(z,flags?15:cap[mz|(1<<a)],1));
  }else{
   int d=col(r,2),md=mask(r,2);for(int i=3;i<n;i++)tail|=put(col(r,i),mask(r,i),i);
   for(int z=0;z<4;z++){
    if((flags&1)&&(a==b||b==z||a==z))continue;
    if((flags&2)&&(d==b||b==z||d==z))continue;
    if(!flags&&pc(mb|(1<<z))<3)continue;
    out.push_back(tail|put(a,(flags&1)?15:cap[ma|(1<<z)],0)|
      put(z,flags?15:cap[(1<<a)|(1<<b)|(1<<d)],1)|put(d,(flags&2)?15:cap[md|(1<<z)],2));
   }
  }}return out;
}
bool term(const V&v,const G&g){
 for(U r:v){if(col(r,0)==col(r,1))continue;bool good=true;
  for(int i=2;i<7&&good;i++)good=pc(mask(r,i))>=(g[i]>>8);if(!good)continue;
  for(int z=0;z<4;z++)if(pc(mask(r,0)|(1<<z))>=3&&pc(mask(r,1)|(1<<z))>=3)return true;
 }return false;
}
struct Node{Info*f;vector<Rel> sym;string path;bool live=true;};using Ptr=shared_ptr<Node>;
map<G,vector<Ptr>> buckets;
using Q=tuple<int,int,Ptr>;priority_queue<Q,vector<Q>,greater<Q>> todo;
long long tested[3]={},terminalCount=0,skip=0,retired=0,expanded=0,accepted=0,partial=0,symct=0;
int minpass=999999,phase=0;
void stats(string label){cout<<label<<" band "<<band<<" phase "<<phase<<" expanded "<<expanded<<" transitions "<<tested[0]<<"/"<<tested[1]<<"/"<<tested[2]
 <<" width8 ends "<<terminalCount<<" subsumed "<<skip<<" retired "<<retired<<" live "<<accepted-retired<<" geometries "<<buckets.size()
 <<" exceptional rows "<<partial<<" orientations "<<symct<<" minpass "<<minpass<<endl;}
void insert(G g,V a,string path){
 auto&f=info(g);auto&h=info(f.h);int n=h.n;Rel r=pack(a,n,f.p,h.h,h.d);
 if(!r.passed){cout<<"ZERO (check original geometry) "<<path<<endl;exit(0);}minpass=min(minpass,r.passed);
 auto &bucket=buckets[h.h];
 for(auto &s:bucket)for(auto &u:s->sym)if(covered(u,r,n)){skip++;return;}
 for(size_t j=0;j<bucket.size();){auto s=bucket[j];bool del=false;
  for(auto &u:s->sym)if(covered(r,u,n)){del=true;break;}
  if(del){s->live=false;symct-=s->sym.size();for(auto &u:s->sym)partial-=u.partial.size();
   s->sym.clear();bucket[j]=bucket.back();bucket.pop_back();retired++;
  }else j++;}
 Ptr s=make_shared<Node>();s->f=&h;s->sym.push_back(move(r));s->path=move(path);
 if(!h.aut.empty()){V raw=unpack(s->sym[0],n,h.d);
  for(P p:h.aut){Rel u=pack(raw,n,p,h.h,h.d);bool found=false;
   for(auto &v:s->sym)if(u==v){found=true;break;}if(!found)s->sym.push_back(move(u));}}
 symct+=s->sym.size();for(auto&u:s->sym)partial+=u.partial.size();
 bucket.push_back(s);accepted++;todo.emplace(s->sym[0].words*(1<<(7-n)),accepted,s);
}
int main(int argc,char**argv){
 init();band=atoi(argv[1]);seconds_=atoi(argv[2]);G g(6);for(int&x:g)cin>>x;int k;cin>>k;V v(k);for(U&x:v)cin>>x;
 trim(g);insert(g,v,"");auto t0=chrono::steady_clock::now();int report=30;
 for(phase=0;phase<=1;phase++){
  if(phase==1){
   int j=0;for(auto&[g,b]:buckets)if(g.size()==7)for(auto&s:b)todo.emplace(s->sym[0].words,-(++j),s);
  }
  while(!todo.empty()){
   auto [score,idx,s]=todo.top();todo.pop();if(!s->live)continue;
   double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
   if(sec>report){stats(to_string(int(sec))+"s");report+=30;}
   if(sec>seconds_||partial>54000000||symct>420000){stats("PARTIAL");return 0;}
   auto& f=*s->f;int n=f.n;V a=unpack(s->sym[0],n,f.d);expanded++;
   for(int j=0;j<n&&s->live;j++){P rot=ord(n,j,1);G g=perm(f.h,rot);V t;t.reserve(a.size());for(U r:a)t.push_back(perm(r,n,rot));
    string prefix=s->path+" "+to_string(j)+"/";
    if(n==7&&phase){terminalCount+=2;if(!term(t,g)){cout<<"ZERO terminal "<<prefix<<endl;return 0;}}
    for(int op:{0,1,2}){
     if(op==0&&(n==3||(g[1]>>8)==2||(g[0]&4)))continue;
     if(op==1&&n==7)continue;if(op==2&&(n!=7||!phase))continue;
     if(phase&&idx<0&&op!=2)continue;
     for(int flags=0;flags<(op==2?4:2)&&s->live;flags++){tested[op]++;
      insert(after(g,op,flags),step(t,g,op,flags),prefix+to_string(op)+to_string(flags));
     }
    }
   }
  }stats(phase?"FIXPOINT width 8":"FIXPOINT width 7");
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d); (p/'exp.cpp').write_text(cpp)
    subprocess.run([shutil.which('g++') or 'clang++','-O3','-march=native','-std=c++17','exp.cpp','-o','exp'],cwd=d,check=True)
    seed=' '.join(map(str,[*geom,len(rows),*rows]))
    # Band 1 forgets all noncycle chords, allowing extra continuations.
    # A closed safe invariant here also certifies every legal sequence.
    subprocess.run([str(p/'exp'),'1','265'],input=seed,text=True,check=True)
```
