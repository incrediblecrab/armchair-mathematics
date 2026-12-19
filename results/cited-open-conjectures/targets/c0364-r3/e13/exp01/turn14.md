```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path

V=[(i,j) for i in range(9) for j in range(9-i)]
I=[v for v in V if min(*v,8-sum(v))>0]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(v):
    return {(v[0]+a,v[1]+b) for a,b in D}&set(V)
E=[(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
A=[[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in I] for v,w in E]
Q=[]
for i,j in I:
    e=[E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
G=[[I.index(tuple((i,j,8-i-j)[a] for a in p[:2])) for i,j in I] for p in itertools.permutations(range(3))]
def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(t) for t in x)+'}'

# For fixed support S, all binary roundings supported on S can be checked
# by intersecting bitsets. For every row and each integer threshold, precompute
# exactly which cube corners satisfy it. Four surviving bits give four
# distinct integral hives, including in an entire unbounded slack branch.
# A second fast test asks for full rank on S only. Its mandatory basis rows
# (coloops) give upper bounds zero on actual slacks. Keep a full 21-column
# fallback: failure of the cheap *sufficient* tests is not an exclusion.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U=uint64_t;using Z=long long;
constexpr int N=21,M=84,P=2147483647,inf=10000000;
int A[M][N]=@A@,Q[N][6]=@Q@,G[6][N]=@G@;
using Iv=array<int,M>;using Xv=array<int,N>;
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
struct Bits{U a=0,b=0;
 void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 bool has(int i)const{return i<64?(a>>i&1):(b>>(i-64)&1);}
 bool operator==(Bits x)const{return a==x.a&&b==x.b;}
 Bits operator|(Bits x)const{return {a|x.a,b|x.b};}
};
unsigned rp[M],rm[M],support,twos;int k,col[N],local[M][12],base[M],rmin[M];
U cube[M][6][64];int words; Iv ar;
struct Row{int n=0,j[4],c[4];}row[M];
int modinv(int x){
 if(x==1||x==P-1)return x;
 Z a=x,b=1;for(int e=P-2;e;e/=2,a=a*a%P)if(e&1)b=b*a%P;return b;
}
struct Record{Bits z,f;unsigned tag=0;int result=0;}cache[2][1<<15];
bool matroid(Bits z,bool global,Bits& forced){
 U h=z.a^(z.b*0x9e3779b97f4a7c15ull);h^=h>>31;h*=0xbf58476d1ce4e5b9ull;
 auto &mem=cache[global][(h^(h>>32))&32767];
 unsigned tag=global?~0u:support;
 if(mem.result&&mem.tag==tag&&mem.z==z){forced=mem.f;return mem.result==1;}
 int d=global?N:k,b[N][2*N]={},at[N]={},rank=0;unsigned movable=0,target=(1u<<d)-1;
 for(int h=0;h<2;h++)for(U s=h?z.b:z.a;s;s&=s-1){
  int i=h*64+__builtin_ctzll(s),x[2*N]={};
  if(global){auto&r=row[i];for(int t=0;t<r.n;t++)x[r.j[t]]=r.c[t]>0?1:P-1;}
  else for(int j=0;j<k;j++){int t=local[i][j];x[j]=t<0?P-1:t;}
  bool dep=true;
  for(int j=0;j<d;j++)if(x[j]){
   if(!b[j][j]){
    at[j]=i;x[d+j]=1;int f=modinv(x[j]);
    for(int l=j;l<2*d;l++)if(x[l])b[j][l]=Z(f)*x[l]%P;
    rank++;dep=false;break;
   }
   int f=x[j];for(int l=j;l<2*d;l++)if(b[j][l]){
    x[l]-=int(Z(f)*b[j][l]%P);if(x[l]<0)x[l]+=P;
   }
  }
  if(dep)for(int j=0;j<d;j++)if(x[d+j])movable|=1u<<j;
  if(rank==d&&movable==target)break;
 }
 forced={};if(rank==d)for(int j=0;j<d;j++)if(!(movable>>j&1))forced.add(at[j]);
 mem={z,forced,tag,rank==d?1:-1};return rank==d;
}
void makecube(){
 int n=0;for(unsigned s=support;s;s&=s-1)col[n++]=__builtin_ctz(s);
 words=(1<<k)/64;
 for(int i=0;i<M;i++){
  unsigned plus=0,minus=0;
  for(int j=0;j<k;j++){
   int c=local[i][j]=A[i][col[j]];if(c>0)plus|=1u<<j;if(c<0)minus|=1u<<j;
  }
  base[i]=__builtin_popcount(plus)-__builtin_popcount(minus);
  rmin[i]=-__builtin_popcount(minus);
  U lo[6]={};
  for(unsigned a=0;a<64;a++){
   int ax=__builtin_popcount(plus&a)-__builtin_popcount(minus&a);
   for(int t=-2;t<=2;t++)if(ax>=t)lo[t+2]|=U(1)<<a;
  }
  for(int j=0;j<words;j++){
   unsigned x=unsigned(j)<<6;
   int ax=__builtin_popcount(plus&x)-__builtin_popcount(minus&x);
   for(int t=-2;t<=3;t++){int b=t-ax;
    cube[i][t+2][j]=b<=-2?~U(0):b>2?0:lo[b+2];}
  }
 }
}
bool cubefour(const Iv&b){
 U bits[64];fill(bits,bits+words,~U(0));
 for(int i=0;i<M;i++){
  int diff=ar[i]-b[i];if(diff%3)abort();int need=diff/3;
  if(need<=rmin[i])continue;if(need>2)return false;
  auto *allowed=cube[i][need+2];U any=0;
  for(int t=0;t<words;t++)any|=(bits[t]&=allowed[t]);
  if(!any)return false;
 }
 int ct=0;for(int t=0;t<words;t++)if((ct+=__builtin_popcountll(bits[t]))>=4)return true;
 return false;
}
int hits,calls;Xv wits[4];
void dfs(const Iv&s,Xv l,Xv u){
 if(hits==4||++calls>3000)return;
 for(bool change=true;change;){
  change=false;
  for(int i=0;i<M;i++){
   auto&r=row[i];int mx=s[i];for(int t=0;t<r.n;t++)mx+=r.c[t]>0?u[r.j[t]]:-l[r.j[t]];
   if(mx<0)return;
   for(int t=0;t<r.n;t++){
    int j=r.j[t];
    if(r.c[t]>0&&l[j]<u[j]-mx){l[j]=u[j]-mx;change=true;}
    if(r.c[t]<0&&u[j]>l[j]+mx){u[j]=l[j]+mx;change=true;}
   }
  }
 }
 int t=-1;for(int j=0;j<N;j++)if(l[j]<u[j]&&(t<0||u[j]-l[j]<u[t]-l[t]))t=j;
 if(t<0){
  for(int i=0;i<M;i++){int v=s[i];for(int j=0;j<N;j++)v+=A[i][j]*l[j];if(v<0)abort();}
  for(int h=0;h<hits;h++)if(wits[h]==l)abort();
  wits[hits++]=l;return;
 }
 int h=u[t];for(int v=l[t];v<=h&&hits<4&&calls<=3000;v++){l[t]=u[t]=v;dfs(s,l,u);}
}
bool widefour(const Iv&b){
 Iv s;for(int i=0;i<M;i++)s[i]=(b[i]-ar[i])/3;
 Xv l,u;l.fill(-1);u.fill(2);hits=calls=0;dfs(s,l,u);return hits==4;
}
Z rl,bl,fl,wide,openct,nmodels,rootbad,weight,openweight;
int nodes;
bool prove(Iv b,Xv l,Xv u,int depth){
 if(++nodes>35000||depth>105)return false;
 Bits prev,forced;bool first=true;
 for(int it=0;;it++){
  if(it>120)return false;
  if(cubefour(b)){fl++;return true;}
  bool fixed=false;
  for(int pass=0;pass<M;pass++){
   bool change=false;
   for(int j=0;j<N;j++)if(l[j]!=-inf||u[j]!=inf)for(int t=0;t<6;t+=2){
    int a=Q[j][t],e=Q[j][t+1];
    if(l[j]!=-inf&&b[a]<b[e]+l[j]){b[a]=b[e]+l[j];change=true;}
    if(u[j]!=inf&&b[e]<b[a]-u[j]){b[e]=b[a]-u[j];change=true;}
    if(b[e]>100000||b[a]>100000)return false;
   }
   if(!change){fixed=true;break;}
  }
  if(!fixed){bl++;return true;}
  Bits z;for(int i=0;i<M;i++)if(!b[i])z.add(i);
  if(!first&&prev==z)break;prev=z;first=false;
  Bits a,e;
  if(!matroid(z,false,a)||!matroid(z,true,e)){rl++;return true;}
  forced=a|e;
  for(int j=0;j<N;j++)for(int t=0;t<6;t+=2){
   int a=Q[j][t],e=Q[j][t+1];
   if(forced.has(a))u[j]=min(u[j],-b[e]);
   if(forced.has(e))l[j]=max(l[j],b[a]);
   if(l[j]>u[j]){bl++;return true;}
  }
 }
 if(cubefour(b)){fl++;return true;}
 int best=-1,bj=-1,bp=0;
 for(int j=0;j<N;j++){
  int v[3];for(int t=0;t<3;t++)v[t]=b[Q[j][2*t]]-b[Q[j][2*t+1]];
  int low=min({v[0],v[1],v[2]}),up=max({v[0],v[1],v[2]});if(low==up)continue;
  if((up-low)%3)abort();
  for(int p:{low,up-3,v[1],v[1]-3})if(p>=low&&p<up){
   int a=0,e=0,g=0,h=0;
   for(int t=0;t<3;t++)if(v[t]>p){a+=!b[Q[j][2*t+1]];g+=min(4,(v[t]-p)/3);}
    else{e+=!b[Q[j][2*t]];h+=min(4,(p+3-v[t])/3);}
   int score=1000*min(a,e)+100*(a+e)+10*min(g,h)+g+h;
   if(score>best){best=score;bj=j;bp=p;}
  }
 }
 if(bj<0||depth>=5){
  if(widefour(b)){wide++;return true;}
  if(bj<0){
   if(openct<2){printf("BALANCED support=%u twos=%u b=",support,twos);for(int a:b)printf("%d,",a);puts("");}
   return false;
  }
 }
 if(bp<l[bj]||bp+3>u[bj])abort();
 Xv v=u;v[bj]=bp;
 if(!prove(b,l,v,depth+1))return false;
 l[bj]=bp+3;return prove(b,l,u,depth+1);
}
unsigned perm(unsigned s,int g){
 unsigned r=0;while(s){int j=__builtin_ctz(s);s&=s-1;r|=1u<<G[g][j];}return r;
}
int main(){
 for(int i=0;i<M;i++)for(int j=0;j<N;j++)if(A[i][j]){
  (A[i][j]>0?rp[i]:rm[i])|=1u<<j;auto&r=row[i];int t=r.n++;r.j[t]=j;r.c[t]=A[i][j];
 }
 for(k=8;k<=12;k++){
  rl=bl=fl=wide=openct=nmodels=rootbad=weight=openweight=0;
  for(support=1;support<(1u<<N);support++)if(__builtin_popcount(support)==k){
   int stab[6],ns=0;bool canon=true;
   for(int g=0;g<6;g++){unsigned a=perm(support,g);if(a<support){canon=false;break;}if(a==support)stab[ns++]=g;}
   if(!canon)continue;
   if(sec()>238){
    printf("PARTIAL k=%d next_support=%u oriented_masks=%lld signed_searches=%lld root_rank_excluded_weight=%lld leaves(rank,balance,cube,wide)=%lld,%lld,%lld,%lld unresolved_weight=%lld\n",
           k,support,weight,nmodels,rootbad,rl,bl,fl,wide,openweight);return 0;
   }
   makecube();
   unsigned high=1u<<(31-__builtin_clz(support)),ss=support^high;
   for(unsigned two=ss;;two=(two-1)&ss){
    int st=0;bool key=true,samesign=false;
    for(int g=0;g<ns&&key;g++){
     unsigned a=perm(two,stab[g]);
     for(unsigned y:{a,support^a}){
      if(y<two){key=false;break;}
      if(y==two){st++;samesign|=(y!=a);}
     }
    }
    if(key){
     int mul=12/st;weight+=mul;
     Bits z;Iv b;
     for(int i=0;i<M;i++){ar[i]=base[i]+__builtin_popcount(rp[i]&two)-__builtin_popcount(rm[i]&two);
      b[i]=(ar[i]%3+3)%3;if(!b[i])z.add(i);}
     Bits f;
     if(!matroid(z,false,f)||!matroid(z,true,f)){rootbad+=mul;}
     else for(int sg=0;sg<(samesign?1:2);sg++){
      twos=sg?(support^two):two;
      if(sg)for(int i=0;i<M;i++){ar[i]=3*base[i]-ar[i];b[i]=(ar[i]%3+3)%3;}
      nodes=0;nmodels++;Xv l,u;l.fill(-inf);u.fill(inf);
      if(!prove(b,l,u,0)){if(openct++<2)printf("OPEN k=%d support=%u twos=%u nodes=%d\n",k,support,twos,nodes);
       openweight+=samesign?mul:mul/2;}
     }
    }
    if(!two)break;
   }
  }
  Z choose=1;for(int j=1;j<=k;j++)choose=choose*(N-j+1)/j;
  if(weight!=(choose<<k))abort();
  printf("COMPLETE k=%d oriented_masks=%lld root_rank_excluded_weight=%lld signed_searches=%lld leaves(rank,balance,cube,wide)=%lld,%lld,%lld,%lld unresolved_weight=%lld elapsed=%.2f\n",
         k,weight,rootbad,nmodels,rl,bl,fl,wide,openweight,sec());fflush(stdout);
 }
}
'''
for key,val in {'A':A,'Q':Q,'G':G}.items():
    src=src.replace('@'+key+'@',init(val))
with tempfile.TemporaryDirectory(prefix='hive_binary_round_') as wd:
    exe=str(Path(wd)/'search')
    b=subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-x','c++','-','-std=c++17',
                      '-O3','-march=native','-o',exe],input=src,text=True,capture_output=True,timeout=32)
    if b.returncode:
        print(b.stderr[-3000:])
    else:
        subprocess.run([exe],check=True,timeout=254)
```
