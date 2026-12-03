```python
from itertools import product
from pathlib import Path
import tempfile, subprocess, shutil, zlib, base64, time
import numpy as np

def canon(w):
    d={}
    return tuple(d.setdefault(v,len(d)) for v in w)
def bits(n):
    while n:
        b=n&-n
        yield b.bit_length()-1
        n-=b

aw=list(product(range(4),repeat=5))
W=[w for w in aw if w==canon(w)]
P=[w for w in W if len(set(w))==3 and all(w[i-1]!=w[i] for i in range(5))]
prof=[(w,0) for w in W]+[(w,t) for w in P for t in (1,2)]
ix={z:i for i,z in enumerate(prof)}
seeds=[int(h,16) for h in """007b044001500000 01fb001001500000 057f800001fc0000 067a006001500000 075a84e001305080 155cccc801926480 157cc80001d80000 15f8080eda002400 15f9111001db0000 15fa808488005080 1ff8023000500000 1ff8028000b43000 1ff8028280003000 1ff8080280002400""".split()]
F=set()
actions=list(product(range(5),(1,-1)))
for k,d in actions:
    p=[ix[canon(tuple(w[(k+d*i)%5] for i in range(5))),t] for w,t in prof]
    F.update(sum(1<<p[i] for i in bits(s)) for s in seeds)
F=sorted(F)
shapes=[k for k in product(range(5),repeat=5) if sum(k)==5 and k==min(k[i:]+k[:i] for i in range(5))]
rows=[[ix.get((canon(w),t),-1) for t in (0,1,2)] for w in aw]
rows += [[aw.index(w) for w in W],F,*shapes]

# Per canonical word, bit D promises that all positions in D see three
# colors. The others still see their two cyclic neighbors' colors.
# Bit 32+D additionally promises, at *every* position outside D, either
# satisfaction or the unused fourth color. This bank exists only for P.
cpp=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <unordered_set>
#include <vector>
#include <chrono>
using namespace std;
using U=uint64_t; using V=uint32_t; using Rel=array<U,51>;
struct Hash{size_t operator()(Rel const&r)const{
 U h=157;for(U x:r)h=(h^(x+(h>>23)))*0x9e3779b185ebca87ULL;return h;
}};
int id[1024][3],c[1024][5],sp[1024],rep[51],ord[51],pw[10][51],pm[10][32];
V downset[32]; U F[72],req[1024][2][32];
vector<Rel> live;
int pc(int m){return __builtin_popcount(m);}
int pos(int g,int j){return (g/2+((g&1)?-j:j)+5)%5;}
void init(){
 for(int a=0;a<1024;a++){
  int z=a,u=0;for(int j=4;j>=0;j--){c[a][j]=1<<(z%4);u|=c[a][j];z/=4;}
  sp[a]=15^u;for(int &x:id[a])if(scanf("%d",&x)!=1)abort();
 }
 for(int &x:rep)if(scanf("%d",&x)!=1)abort();
 for(U &x:F){unsigned long long y;if(scanf("%llu",&y)!=1)abort();x=y;}
 for(int D=0;D<32;D++){
  for(int s=D;;s=(s-1)&D){downset[D]|=V(1)<<s;if(!s)break;}
  for(int g=0;g<10;g++)for(int j=0;j<5;j++)if(D>>pos(g,j)&1)pm[g][D]|=1<<j;
 }
 for(int i=0;i<51;i++){
  ord[i]=i;
  for(int g=0;g<10;g++){
   int z=0;for(int j=0;j<5;j++)z=4*z+__builtin_ctz(c[rep[i]][pos(g,j)]);
   pw[g][i]=id[z][0];
  }
 }
 stable_sort(ord,ord+51,[](int i,int j){return (id[rep[i]][1]>=0)>(id[rep[j]][1]>=0);});
}
V transform(V a,int g){
 if(!a || a==~V(0))return a;
 V b=0;while(a){b|=V(1)<<pm[g][__builtin_ctz(a)];a&=a-1;}return b;
}
Rel rot(const Rel&a,int g){
 Rel b{};for(int i=0;i<51;i++)b[pw[g][i]]=U(transform(V(a[i]),g))|(U(transform(V(a[i]>>32),g))<<32);
 return b;
}
bool covers(const Rel&a,const Rel&b){
 for(int i:ord)if(b[i]&~a[i])return false;return true;
}
bool redundant(const Rel&a){for(const auto&b:live)if(covers(a,b))return true;return false;}
void add(const Rel&a){
 if(redundant(a))return;
 for(int g=0;g<10;g++){
  Rel b=rot(a,g);if(redundant(b))continue;
  live.erase(remove_if(live.begin(),live.end(),[&](const Rel&r){return covers(r,b);}),live.end());
  live.push_back(b);
 }
}
Rel cap(int M){
 Rel r{};
 for(int w=0;w<51;w++){
  int b=rep[w],*x=c[b];
  for(int h=1;h<=8;h*=2){
   int seen[5],hub=15^sp[b],t=0;bool ok=true;
   for(int i=0;i<5;i++){
    seen[i]=h|x[(i+4)%5]|x[(i+1)%5];
    if(M>>i&1){
     int tm=h|x[i]|x[(i+1)%5];if(pc(tm)!=3){ok=false;break;}
     hub|=15^tm;t|=(1<<i)|(1<<((i+1)%5));
    }
   }
   if(!ok||pc(hub)<3)continue;
   int D=t,need=0;
   for(int i=0;i<5;i++){if(pc(seen[i])>=3)D|=1<<i;if(!(seen[i]&sp[b]))need|=1<<i;}
   U q=downset[D];r[w]|=q;
   if(id[b][1]>=0 && !(need&~D))r[w]|=q<<32;
  }
 }
 return r;
}
void shape(int *k){
 int adj[10]={},fs[10][3],t[1024]={},n=0,s=0;
 auto face=[&](int a,int b,int c){
  fs[n][0]=a;fs[n][1]=b;fs[n][2]=c;t[1<<n]=(1<<a)|(1<<b)|(1<<c);n++;
  adj[a]|=(1<<b)|(1<<c);adj[b]|=(1<<a)|(1<<c);adj[c]|=(1<<a)|(1<<b);
 };
 for(int i=0;i<5;i++){
  for(int j=0;j<k[i];j++){face(i,5+s,5+(s+1)%5);s=(s+1)%5;}
  face(i,(i+1)%5,5+s);
 }
 for(int m=1;m<1024;m++)t[m]=t[m&-m]|t[m&(m-1)];
 vector<Rel> out(72*1024);
 for(int bi=0;bi<51;bi++){
  int b=rep[bi];bool rich=id[b][1]>=0;
  fill(&req[0][0][0],&req[0][0][0]+1024*64,U(0));
  for(int a=0;a<1024;a++){
   int x[10],rain=0,innerWeak=0,innerStrong=0,D=0,need=0;
   copy(c[a],c[a]+5,x);copy(c[b],c[b]+5,x+5);
   for(int i=0;i<10;i++){
    int z=0;for(int h=adj[i];h;h&=h-1)z|=x[__builtin_ctz(h)];
    if(pc(x[fs[i][0]]|x[fs[i][1]]|x[fs[i][2]])==3)rain|=1<<i;
    if(i<5){
     if(pc(z)<3)innerWeak|=1<<i;
     if(pc(z|sp[a])<3)innerStrong|=1<<i;
    }else{
     if(pc(z)>=3)D|=1<<(i-5);
     if(!(z&sp[b]))need|=1<<(i-5);
    }
   }
   U f=U(1)<<id[a][0],strong=0,weak=0;
   if(id[a][1]>=0){strong=U(1)<<id[a][1];weak=U(1)<<id[a][2];}
   for(int m=rain;;m=(m-1)&rain){
    int u=t[m],d=D|(u>>5);
    U valid=f;if(!(innerWeak&~u))valid|=weak;if(!(innerStrong&~u))valid|=strong;
    req[m][0][d]|=valid;if(rich && !(need&~d))req[m][1][d]|=valid;
    if(!m)break;
   }
  }
  for(int m=0;m<1024;m++){
   int N[2]={},opts[2][32];for(int j=0;j<=int(rich);j++)
    for(int d=30;d>=0;d--)if(req[m][j][d])opts[j][N[j]++]=d;
   for(int fi=0;fi<72;fi++){
    U f=F[fi],q=0;
    for(int j=0;j<=int(rich);j++){
     V z=0;if(f&req[m][j][31])z=~V(0);
     else for(int h=0;h<N[j];h++){
      int d=opts[j][h];if(f&req[m][j][d])z|=downset[d];
     }
     q|=U(z)<<(32*j);
    }
    out[m*72+fi][bi]=q;
   }
  }
 }
 unordered_set<Rel,Hash> seen;for(const Rel&r:out)if(seen.insert(r).second)add(r);
}
int main(int argc,char**argv){
 init();for(int m=0;m<32;m++)add(cap(m));
 fprintf(stderr,"projected cap antichain %zu\n",live.size());
 auto start=chrono::steady_clock::now();int k[5],n=0;
 while(scanf("%d%d%d%d%d",k,k+1,k+2,k+3,k+4)==5){
  shape(k);n++;
  double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
  fprintf(stderr,"shape %d/25 cumulative minimal sets %zu time %.1f\n",n,live.size(),sec);fflush(stderr);
  if(sec>165)break;
 }
 set<Rel> reps;int minf=52,maxf=0;
 for(auto&r:live){
  int ct=0;for(U z:r)ct+=int(z>>31)&1;minf=min(minf,ct);maxf=max(maxf,ct);
  Rel v=r;for(int g=1;g<10;g++)v=min(v,rot(r,g));reps.insert(v);
 }
 fprintf(stderr,"shapes %d minimal sets %zu orbits %zu finished range %d..%d\n",n,live.size(),reps.size(),minf,maxf);
 for(const auto&r:reps)if(fwrite(r.data(),sizeof(U),51,stdout)!=51)abort();
}
'''
with tempfile.TemporaryDirectory() as td:
    src=Path(td)/"leaf.cpp";exe=Path(td)/"leaf"
    src.write_text(cpp)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    data="\n".join(" ".join(map(str,row)) for row in rows).encode()
    ret=subprocess.run([str(exe)],input=data,stdout=subprocess.PIPE,check=True)
    raw=np.frombuffer(ret.stdout,np.uint64).astype("<u8").tobytes()
    enc=base64.b85encode(zlib.compress(raw,9)).decode()
    print("orbit representatives: compressed characters",len(enc))
    if len(enc)<=20000:print(enc)
```
