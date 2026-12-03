```python
from pathlib import Path
from itertools import product
import base64, zlib, tempfile, subprocess, shutil, hashlib
import numpy as np

enc = """c-rk&O|pX^45rh0<1*8QCvoA@Q*aiR@95Mj;gOg?ZAY=bhH)4P<nK!Y#(XyUk@nJq^a{UZ|6YEa1s5++Zr{=KYwI{2P2Yd5m(>2$|E>H%srpRyuf;_=|4I08Uu)G%N$=iv)vSw}{(kG_Ib6=x$Bs@g4k^C44uN94jHht{4{PO-_;Y#uT-fh%aD9OfIJkV2%k(_UuU#J)H_2bI-=iOfx`F>ZKCj|}>a_FR&a>g7<>{hcSidO6c`YtdTrm%DWa~x9Ba$ziAL=jGxv2|_SNb@QAL5e6kK8ZdsT?L(%V#Z57xH}g%-_fDlW<wwKdio^9$@RWaZ&D5OjquA>E4fWK*1#=Po9f*!h7=HdyjP^iT5?+`;r|=%Ew=DiXK_sHBe{f4YxpOS9iT#a=0(;rg5{zQu_u=&Of|(d{`^4p>lpkO6#R*nrs|gZ>RkO^wZq7?X*6adG7mpy<>4f|D)ew*7}6n5A<~->MiJ3*Eg~+t&bF!<vZCq@?P^!<&*!&w?^XM0kf<yng"""
leaf=np.frombuffer(zlib.decompress(base64.b85decode(enc)),"<u8").reshape(14,51)
ks=[k for k in product(range(5),repeat=5) if sum(k)==5 and k==min(k[i:]+k[:i] for i in range(5))]
assert len(ks)==25

# Audit one invariant against all three constructors, including a sleeve whose
# input may already contain junctions. No previous sleeve closure is assumed.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using V=uint32_t;using Rel=array<U,51>;
int col[1024][5],wi[1024],rep[51],sp[1024],permw[10][51],permd[10][32],ord[51];
bool rich[51];V down[32];vector<Rel> front;
int pc(int m){return __builtin_popcount(m);}
int ct(int m){return __builtin_ctz(m);}
int pos(int g,int j){return (5+g/2+(g%2?-j:j))%5;}
int word(int*c,int*p){int w=0;for(int j=0;j<5;j++)w=4*w+ct(c[p[j]]);return w;}
void init(){
 int n=0;for(int k=0;k<1024;k++){
  int z=k,m[4]={-1,-1,-1,-1},a=0,w=0,used=0;bool pr=true;
  for(int j=4;j>=0;j--){col[k][j]=1<<(z%4);used|=col[k][j];z/=4;}
  for(int j=0;j<5;j++){int c=ct(col[k][j]);if(m[c]<0)m[c]=a++;
   w=4*w+m[c];pr&=col[k][j]!=col[k][(j+4)%5];}
  sp[k]=15^used;if(w==k){rep[n]=k;rich[n]=pr&&a==3;wi[k]=n++;}else wi[k]=wi[w];
 }
 assert(n==51);
 for(int i=0;i<51;i++){
  ord[i]=i;for(int g=0;g<10;g++){int w=0;for(int j=0;j<5;j++)w=4*w+ct(col[rep[i]][pos(g,j)]);permw[g][i]=wi[w];}
 }
 stable_sort(ord,ord+51,[](int a,int b){return rich[a]>rich[b];});
 for(int d=0;d<32;d++){
  for(int s=d;;s=(s-1)&d){down[d]|=V(1)<<s;if(!s)break;}
  for(int g=0;g<10;g++)for(int j=0;j<5;j++)if(d>>pos(g,j)&1)permd[g][d]|=1<<j;
 }
}
Rel rot(const Rel&a,int g){
 Rel b{};for(int i=0;i<51;i++)for(int e=0;e<2;e++){
  V m=a[i]>>(32*e),q=0;
  if(m==~V(0))q=m;else while(m){q|=V(1)<<permd[g][ct(m)];m&=m-1;}
  b[permw[g][i]]|=U(q)<<(32*e);
 }return b;
}
bool covers(const Rel&a,const Rel&b){for(int i:ord)if(b[i]&~a[i])return false;return true;}
bool has(const Rel&a,const vector<Rel>&f){for(auto&b:f)if(covers(a,b))return true;return false;}
void add(const Rel&a){
 if(has(a,front))return;
 for(int g=0;g<10;g++){
  Rel b=rot(a,g);if(has(b,front))continue;
  front.erase(remove_if(front.begin(),front.end(),[&](const Rel&z){return covers(z,b);}),front.end());
  front.push_back(b);
 }
}
int finished(const Rel&a){int n=0;for(U h:a)n+=(h>>31)&1;return n;}
U output(int w,int d,int lack){U z=down[d];if(rich[w]&&!(lack&~d))z|=z<<32;return z;}
Rel cap(int mark){
 Rel a{};
 for(int w=0;w<51;w++)for(int h=1;h<=8;h*=2){
  int b=rep[w],*x=col[b],hub=15^sp[b],d=0,lack=0;bool ok=true;
  for(int j=0;j<5;j++){
   int m=x[(j+4)%5]|x[(j+1)%5]|h;if(pc(m)>=3)d|=1<<j;if(!(m&sp[b]))lack|=1<<j;
   if(mark>>j&1){
    int tm=h|x[j]|x[(j+1)%5];if(pc(tm)!=3){ok=false;break;}
    hub|=15^tm;d|=(1<<j)|(1<<((j+1)%5));
   }
  }
  if(ok&&pc(hub)>=3)a[w]|=output(w,d,lack);
 }
 return a;
}
int L[]={0,1,2,6,5},R[]={0,5,6,3,4},H[]={2,3,6},O[]={0,1,2,3,4};
struct Q{int w,l,r,done[2][2][2]{},lack[2][2][2]{};bool rain;unordered_map<U,U> cache[2];};
vector<Q> qs;map<U,int> codes;
struct Choice{int e,l,r;};vector<vector<Choice>> ch;
int encode(U h){
 auto it=codes.find(h);if(it!=codes.end())return it->second;
 int id=ch.size();codes[h]=id;ch.emplace_back();
 for(int e=0;e<2;e++)for(int d=0;d<32;d++){
  if(!(h&(U(1)<<(32*e+d))))continue;
  bool keep=e || !(h&(U(1)<<(32+d)));
  for(int j=0;j<5 && keep;j++)if(!(d>>j&1) && (h&(U(1)<<(32*e+(d|(1<<j))))))keep=false;
  if(keep){
   int l=0,r=0;for(int j=0;j<5;j++)if(d>>j&1){l|=1<<L[j];r|=1<<R[j];}
   ch[id].push_back({e,l,r});
  }
 }
 return id;
}
void makejoins(){
 int adj[7]={};auto cycle=[&](int*p,int n){for(int i=0;i<n;i++){
  int u=p[i],v=p[(i+1)%n];adj[u]|=1<<v;adj[v]|=1<<u;
 }};cycle(L,5);cycle(R,5);cycle(O,5);cycle(H,3);
 for(int w=0;w<51;w++)for(int x=1;x<=8;x*=2)for(int y=1;y<=8;y*=2){
  int c[7];copy_n(col[rep[w]],5,c);c[5]=x;c[6]=y;
  int l=word(c,L),r=word(c,R);Q q{};q.w=w;q.l=wi[l];q.r=wi[r];q.rain=pc(c[2]|c[3]|y)==3;
  for(int g=0;g<2;g++)for(int a=0;a<2;a++)for(int b=0;b<2;b++){
   int m[7]={};
   for(int v=0;v<7;v++)for(int n=adj[v];n;n&=n-1)m[v]|=c[ct(n)];
   if(g)for(int v:H)m[v]=15;
   if(a)for(int v:L)m[v]|=sp[l];if(b)for(int v:R)m[v]|=sp[r];
   for(int v=0;v<7;v++){if(pc(m[v])>=3)q.done[g][a][b]|=1<<v;
    if(v<5 && !(m[v]&sp[rep[w]]))q.lack[g][a][b]|=1<<v;}
  }
  qs.push_back(move(q));
 }
}
void binary(){
 assert(encode(0)==0);makejoins();
 for(int depth=1;depth<=3;depth++){
  auto last=front;vector<array<int,51>> ids(last.size());
  for(int i=0;i<(int)last.size();i++)for(int j=0;j<51;j++)ids[i][j]=encode(last[i][j]);
  int misses[2]={},mn[2]={52,52};
  for(auto&a:ids)for(auto&b:ids)for(int g=0;g<2;g++){
   Rel h{};for(auto&q:qs){
    int i=a[q.l],j=b[q.r];if(!i||!j||(g&&!q.rain))continue;
    U key=(U(i)<<32)|U(j);auto &cache=q.cache[g];auto it=cache.find(key);
    if(it==cache.end()){
     U v=0;for(auto l:ch[i])for(auto r:ch[j]){
      int d=q.done[g][l.e][r.e]|l.l|r.r;
      if((d&96)==96)v|=output(q.w,d&31,q.lack[g][l.e][r.e]);
     }it=cache.emplace(key,v).first;
    }
    h[q.w]|=it->second;
   }
   if(!has(h,last)){misses[g]++;add(h);}mn[g]=min(mn[g],finished(h));
  }
  fprintf(stderr,"binary depth %d inputs %zu outputs per guard %zu misses %d,%d minimum finished %d,%d frontier %zu\n",
    depth,last.size(),last.size()*last.size(),misses[0],misses[1],mn[0],mn[1],front.size());
  if(!misses[0]&&!misses[1])return;
 }
 abort();
}
struct Stats{int cases=0,miss=0,mn=52;};
Stats unary(int*k){
 int adj[10]={},fs[10][3],touch[1024]={},n=0,s=0;
 auto face=[&](int a,int b,int c){
  fs[n][0]=a;fs[n][1]=b;fs[n][2]=c;touch[1<<n]=(1<<a)|(1<<b)|(1<<c);n++;
  adj[a]|=(1<<b)|(1<<c);adj[b]|=(1<<a)|(1<<c);adj[c]|=(1<<a)|(1<<b);
 };
 for(int i=0;i<5;i++){
  for(int j=0;j<k[i];j++){face(i,5+s,5+(s+1)%5);s=(s+1)%5;}
  face(i,(i+1)%5,5+s);
 }
 assert(n==10 && s==0);
 for(int m=1;m<1024;m++)touch[m]=touch[m&-m]|touch[m&(m-1)];
 Stats stat;
 for(int i0=0;i0<(int)front.size();i0+=64){
  int count=min(64,int(front.size())-i0);
  U support[51][2][32]={};
  for(int i=0;i<count;i++)for(int w=0;w<51;w++){
   U f=front[i0+i][w];while(f){int z=__builtin_ctzll(f);support[w][z/32][z%32]|=U(1)<<i;f&=f-1;}
  }
  vector<Rel> images(count*1024);
  for(int w=0;w<51;w++){
   int b=rep[w];U req[1024][2][32]={};
   for(int a=0;a<1024;a++){
    int c[10],rain=0,bad=0,badplus=0,done=0,lack=0;
    copy_n(col[a],5,c);copy_n(col[b],5,c+5);
    for(int v=0;v<10;v++){
     int seen=0;for(int t=adj[v];t;t&=t-1)seen|=c[ct(t)];
     if(pc(c[fs[v][0]]|c[fs[v][1]]|c[fs[v][2]])==3)rain|=1<<v;
     if(v<5){if(pc(seen)<3)bad|=1<<v;if(pc(seen|sp[a])<3)badplus|=1<<v;}
     else{if(pc(seen)>=3)done|=1<<(v-5);if(!(seen&sp[b]))lack|=1<<(v-5);}
    }
    for(int m=rain;;m=(m-1)&rain){
     int t=touch[m],d=done|(t>>5);
     U valid=support[wi[a]][0][bad&~t]|support[wi[a]][1][badplus&~t];
     req[m][0][d]|=valid;if(rich[w]&&!(lack&~d))req[m][1][d]|=valid;
     if(!m)break;
    }
   }
   for(int m=0;m<1024;m++)for(int e=0;e<=int(rich[w]);e++){
    U *z=req[m][e],best=z[31];U bank=U(~V(0))<<(32*e);
    for(U q=best;q;q&=q-1)images[m*count+__builtin_ctzll(q)][w]|=bank;
    for(int d=0;d<31;d++){
     U val=U(down[d])<<(32*e);
     for(U q=z[d]&~best;q;q&=q-1)images[m*count+__builtin_ctzll(q)][w]|=val;
    }
   }
  }
  for(int m=0;m<1024;m++)for(int i=0;i<count;i++){
   auto&h=images[m*count+i];stat.cases++;
   if(!has(h,front)){
    if(!stat.miss)fprintf(stderr,"first missed sleeve of shape %d%d%d%d%d: sorted input %d mark %d finished %d\n",
      k[0],k[1],k[2],k[3],k[4],i0+i,m,finished(h));
    stat.miss++;
   }stat.mn=min(stat.mn,finished(h));
  }
 }
 return stat;
}
int main(){
 init();for(int i=0;i<14;i++){
  Rel a{};for(U&h:a){unsigned long long z;if(scanf("%llu",&z)!=1)abort();h=z;}add(a);
 }
 assert(front.size()==72);binary();sort(front.begin(),front.end());assert(front.size()==107);
 int base=0;for(int m=0;m<32;m++)base+=has(cap(m),front);
 fprintf(stderr,"cap markings containing invariant %d/32\n",base);
 int k[5],n=0;Stats total;
 while(scanf("%d%d%d%d%d",k,k+1,k+2,k+3,k+4)==5){
  auto z=unary(k);total.cases+=z.cases;total.miss+=z.miss;total.mn=min(total.mn,z.mn);n++;
 }
 fprintf(stderr,"unary audit %d shapes %d images %d inclusions %d missed minimum finished %d\n",
  n,total.cases,total.cases-total.miss,total.miss,total.mn);
 set<Rel> reps;for(auto&a:front){Rel r=a;for(int g=1;g<10;g++)r=min(r,rot(a,g));reps.insert(r);}
 for(auto&r:reps)if(fwrite(r.data(),sizeof(U),51,stdout)!=51)abort();
}
'''
with tempfile.TemporaryDirectory() as td:
    src=Path(td)/"audit.cpp"; exe=Path(td)/"audit"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    data="\n".join(" ".join(map(str,row)) for row in [*leaf,*ks]).encode()
    ret=subprocess.run([str(exe)],input=data,stdout=subprocess.PIPE,check=True)
    raw=np.frombuffer(ret.stdout,np.uint64).astype("<u8").tobytes()
    print("orbit representatives",len(raw)//408,"SHA256 (sorted reps, 51 LE uint64 each)",hashlib.sha256(raw).hexdigest())
    print("certificate (zlib, base85)",base64.b85encode(zlib.compress(raw,9)).decode())
```
