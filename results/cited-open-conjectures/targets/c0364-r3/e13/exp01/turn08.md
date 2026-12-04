```python
import itertools, math, shutil, subprocess, tempfile
from pathlib import Path

V = [(i,j) for i in range(9) for j in range(9-i)]
I = [p for p in V if min(*p,8-sum(p))>0]
bar = [(i-1,j-1,7-i-j) for i,j in I]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(p):
    return {(p[0]+a,p[1]+b) for a,b in D} & set(V)
E = [(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
A = [[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in I] for v,w in E]
Q = []
for i,j in I:
    e = [E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
G = [[bar.index(tuple(b[l] for l in p)) for b in bar] for p in itertools.permutations(range(3))]
rot = [[bar.index(b[t:]+b[:t]) for b in bar] for t in range(3)]
core = [j for j,b in enumerate(bar) if max(b)<4]
J = [j for j,b in enumerate(bar) if b[0]>=3]
tip = [j for j,b in enumerate(bar) if b[0]>=4]
rr = [i for i in range(84) if any(A[i][j] for j in J)]
K = sorted({j for i in rr for j,c in enumerate(A[i]) if c})
other = [j for j in K if j not in tip]
group = [[core.index(rot[t][j]) for j in other] for t in range(3)]
tips = [[rot[t][j] for j in tip] for t in range(3)]
qr, side = [], []
for e in Q:
    v = [A[e[0]][j]-A[e[1]][j] for j in range(21)]
    if not any(x and j not in K for j,x in enumerate(v)) and set(rr)&set(e):
        qr.append([v[j] for j in other+tip])
        side.append([sum(1<<rr.index(i) for i in e[z::2] if i in rr) for z in (0,1)])
assert (len(core),len(rr),len(qr),len(other))==(12,33,8,10)
def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(t) for t in x)+'}'

# Fuse the cap join with the all-boundary verifier. In the verifier store
# b=3RY+Ar directly. At each node b is a lower bound, not a purported
# hive. Bounds on the common opposite-pair differences are in scaled slack
# units and preserve the residue. All four offsets are checked at the node.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;using Z=long long;
constexpr int N=21,M=84,P=2147483647,INF=10000000;
int A[M][N]=@A,Q[N][6]=@Q,G[6][N]=@G,core[12]=@CORE,group[3][10]=@GROUP,tip[3][3]=@TIP;
int CJ[33][6]=@CJ,CK[33][13]=@CK,CQ[8][13]=@CQ;
U side[8][2]=@SIDE;
using Iv=array<int,M>;using Xv=array<int,N>;
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
int inv127[127],pow3[13];U cc[6];
bool caprank(U z){
 for(int j=0;j<6;j++)if(!(cc[j]&z))return false;
 int B[6][6]={},rk=0;
 while(z){
  int i=__builtin_ctzll(z);z&=z-1;int x[6];for(int j=0;j<6;j++)x[j]=(CJ[i][j]+127)%127;
  for(int j=0;j<6;j++)if(x[j]){
   if(!B[j][j]){
    if(++rk==6)return true;
    int f=inv127[x[j]];for(int l=j;l<6;l++)B[j][l]=x[l]*f%127;
    break;
   }
   int f=127-x[j];for(int l=j;l<6;l++)x[l]=(x[l]+f*B[j][l])%127;
  }
 }
 return false;
}
bool captest(U z,unsigned charges){
 if(!caprank(z))return false;
 int t=-1,best=0;
 for(unsigned a=charges;a;a&=a-1){
  int j=__builtin_ctz(a),p=__builtin_popcountll(z&side[j][0]),m=__builtin_popcountll(z&side[j][1]);
  if(p&&m&&8*min(p,m)+p+m>best){best=8*min(p,m)+p+m;t=j;}
 }
 if(t<0)return true;
 charges^=1u<<t;
 return captest(z&~side[t][0],charges)||captest(z&~side[t][1],charges);
}
unsigned tab[59049][4],on[3][27],two[3][27];
void captables(){
 for(int i=1;i<127;i++)for(int j=1;j<127;j++)if(i*j%127==1)inv127[i]=j;
 for(int i=0;i<33;i++)for(int j=0;j<6;j++)if(CJ[i][j])cc[j]|=U(1)<<i;
 int low[41][27]={},wt[27]={};
 for(int h=0;h<27;h++)for(int j=0;j<3;j++){
  int x=h/pow3[j]%3;wt[h]+=x!=0;
  for(int t=0;t<3;t++){
   if(x)on[t][h]|=1u<<tip[t][j];
   if(x==2)two[t][h]|=1u<<tip[t][j];
  }
  for(int i=0;i<41;i++)low[i][h]+=(i<33?CK[i][10+j]:CQ[i-33][10+j])*x;
 }
 int hits=0;
 for(int c=0;c<59049;c++){
  int base[41]={};
  for(int j=0;j<10;j++){
   int x=c/pow3[j]%3;
   for(int i=0;i<41;i++)base[i]+=(i<33?CK[i][j]:CQ[i-33][j])*x;
  }
  for(int h=0;h<27;h++){
   U z=0;unsigned signs=0;
   for(int i=0;i<33;i++)if((base[i]+low[i][h])%3==0)z|=U(1)<<i;
   for(int i=0;i<8;i++)if((base[33+i]+low[33+i][h])%3)signs|=1u<<i;
   if(captest(z,signs)){tab[c][wt[h]]|=1u<<h;hits++;}
  }
 }
 if(hits!=828571)abort();
}
struct Row{int n=0,j[4],c[4];unsigned p=0,m=0;} row[M];
struct Bits{U a=0,b=0;void set(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 bool operator==(const Bits&x)const{return a==x.a&&b==x.b;}};
Bits col[N];
// Cache only results of the exact all-column rank test; all lookups
// compare all 84 eligibility bits, so hash collisions cannot close a leaf.
constexpr int CS=1<<18;
struct Cache{Bits z;int result=0;} cache[CS];
int inverse(int x){
 if(x==1||x==P-1)return x;
 Z a=x,b=1;for(int e=P-2;e;e/=2,a=a*a%P)if(e&1)b=b*a%P;return b;
}
bool rankcalc(Bits z){
 for(auto c:col)if(!(c.a&z.a)&&!(c.b&z.b))return false;
 int B[N][N]={},rk=0;
 for(int ix=0;ix<2;ix++)for(U bits=ix?z.b:z.a;bits;bits&=bits-1){
  int i=64*ix+__builtin_ctzll(bits),x[N]={};
  for(int t=0;t<row[i].n;t++)x[row[i].j[t]]=row[i].c[t]>0?1:P-1;
  for(int j=0;j<N;j++)if(x[j]){
   if(!B[j][j]){
    if(++rk==N)return true;
    int f=inverse(x[j]);for(int h=j;h<N;h++)if(x[h])B[j][h]=Z(f)*x[h]%P;
    break;
   }
   int f=x[j];for(int h=j;h<N;h++)if(B[j][h]){
    x[h]-=int(Z(f)*B[j][h]%P);if(x[h]<0)x[h]+=P;
   }
  }
 }
 return false;
}
bool full(Bits z){
 U h=z.a^(z.b*0x9e3779b97f4a7c15ull);h^=h>>31;h*=0xbf58476d1ce4e5b9ull;
 Cache &c=cache[(h^(h>>32))&(CS-1)];
 if(c.result&&c.z==z)return c.result>0;
 bool ok=rankcalc(z);c={z,ok?1:-1};return ok;
}
Iv ar;Xv wits[4];int wn,wc,limit;
void offsets(const Iv&s,Xv l,Xv u){
 if(wn>=4||++wc>limit)return;
 for(bool change=true;change;){
  change=false;
  for(int i=0;i<M;i++){
   auto &r=row[i];int mx=s[i];
   for(int t=0;t<r.n;t++)mx+=r.c[t]>0?u[r.j[t]]:-l[r.j[t]];
   if(mx<0)return;
   for(int t=0;t<r.n;t++){
    int j=r.j[t];
    if(r.c[t]>0&&l[j]<u[j]-mx){l[j]=u[j]-mx;change=true;}
    if(r.c[t]<0&&u[j]>l[j]+mx){u[j]=l[j]+mx;change=true;}
   }
  }
 }
 int j=-1;
 for(int h=0;h<N;h++)if(l[h]<u[h]&&(j<0||u[h]-l[h]<u[j]-l[j]))j=h;
 if(j<0){
  for(int i=0;i<M;i++){
   int a=s[i];for(int t=0;t<row[i].n;t++)a+=row[i].c[t]*l[row[i].j[t]];
   if(a<0)abort();
  }
  for(int i=0;i<wn;i++)if(l==wits[i])abort();
  wits[wn++]=l;return;
 }
 int b=u[j];for(int v=l[j];v<=b&&wn<4&&wc<=limit;v++){
  l[j]=u[j]=v;offsets(s,l,u);
 }
}
bool get4(const Iv&s,int a,int b,int lim){
 Xv l,u;l.fill(a);u.fill(b);wn=wc=0;limit=lim;offsets(s,l,u);return wn==4;
}
int nodes;
Z rankleaves,fourleaves,cycles,balanced,cutoffs,rootrank,rootlocal;
unsigned curS,curT;
bool prove(Iv b,Xv l,Xv u,int depth){
 if(++nodes>35000||depth>120){cutoffs++;return false;}
 bool fix=false;
 for(int iter=0;iter<M;iter++){
  bool ch=false;
  for(int j=0;j<N;j++)if(l[j]!=-INF||u[j]!=INF){
   for(int t=0;t<6;t+=2){
    int a=Q[j][t],e=Q[j][t+1];
    if(l[j]!=-INF&&b[a]<b[e]+l[j]){b[a]=b[e]+l[j];ch=true;}
    if(u[j]!=INF&&b[e]<b[a]-u[j]){b[e]=b[a]-u[j];ch=true;}
    if(b[e]>100000||b[a]>100000){cutoffs++;return false;}
   }
  }
  if(!ch){fix=true;break;}
 }
 if(!fix){cycles++;return true;}
 Bits z;
 for(int i=0;i<M;i++)if(!b[i])z.set(i);
 if(!full(z)){rankleaves++;return true;}
 Iv s;
 for(int i=0;i<M;i++){
  if((b[i]-ar[i])%3)abort();
  s[i]=(b[i]-ar[i])/3;
 }
 if(get4(s,0,1,60)||get4(s,-1,2,300)){fourleaves++;return true;}
 int best=-1,jbest=-1,pbest=0;
 for(int j=0;j<N;j++){
  int v[3];for(int t=0;t<3;t++)v[t]=b[Q[j][2*t]]-b[Q[j][2*t+1]];
  int low=min({v[0],v[1],v[2]}),up=max({v[0],v[1],v[2]});
  if(low==up)continue;
  if((up-low)%3)abort();
  for(int p: {low,up-3,low+3*((up-low)/6),v[1],v[1]-3})if(p>=low&&p<up){
   int a=0,e=0,g=0,h=0;
   for(int t=0;t<3;t++){
    if(v[t]>p){a+=!b[Q[j][2*t+1]];g+=min(4,(v[t]-p)/3);}
    else{e+=!b[Q[j][2*t]];h+=min(4,(p+3-v[t])/3);}
   }
   int score=1000*min(a,e)+100*(a+e)+10*min(g,h)+g+h;
   if(score>best){best=score;jbest=j;pbest=p;}
  }
 }
 if(jbest<0){
  if(get4(s,-3,4,12000)){fourleaves++;return true;}
  if(balanced++<2){
   printf("BALANCED residual support=%u twos=%u s=",curS,curT);
   for(int x:s)printf("%d,",x);printf(" box_found=%d\n",wn);fflush(stdout);
  }
  return false;
 }
 if(pbest<l[jbest]||pbest+3>u[jbest])abort();
 Xv v=u;v[jbest]=pbest;
 if(!prove(b,l,v,depth+1))return false;
 l[jbest]=pbest+3;return prove(b,l,u,depth+1);
}
// Fast local sign contradictions: try a bounded search that can return
// only "impossible" or "unresolved", never a positive vertex claim.
Bits site[21][2];
bool obstruction(Bits z,unsigned signs,int depth){
 if(!full(z))return true;
 if(!depth)return false;
 int bj=-1,best=0;
 for(unsigned u=signs;u;u&=u-1){
  int j=__builtin_ctz(u);
  int a=__builtin_popcountll(z.a&site[j][0].a)+__builtin_popcountll(z.b&site[j][0].b);
  int b=__builtin_popcountll(z.a&site[j][1].a)+__builtin_popcountll(z.b&site[j][1].b);
  if(a&&b&&min(a,b)*12+a+b>best){best=min(a,b)*12+a+b;bj=j;}
 }
 if(bj<0)return false;signs^=1u<<bj;
 for(int d=0;d<2;d++){
  auto a=site[bj][d];if(!obstruction({z.a&~a.a,z.b&~a.b},signs,depth-1))return false;
 }
 return true;
}
unsigned transf(unsigned s,int g){
 unsigned r=0;while(s){int j=__builtin_ctz(s);s&=s-1;r|=1u<<G[g][j];}return r;
}
int main(){
 pow3[0]=1;for(int i=1;i<=12;i++)pow3[i]=pow3[i-1]*3;
 captables();
 for(int i=0;i<M;i++)for(int j=0;j<N;j++)if(A[i][j]){
  auto &r=row[i];int t=r.n++;r.j[t]=j;r.c[t]=A[i][j];(A[i][j]>0?r.p:r.m)|=1u<<j;col[j].set(i);
 }
 for(int j=0;j<N;j++)for(int t=0;t<6;t++)site[j][t%2].set(Q[j][t]);
 Z target[22]=@HIST;
 for(int k: {8,19,9,18,10,17,11,16,12,15,13,14}){
  rankleaves=fourleaves=cycles=balanced=cutoffs=rootrank=rootlocal=0;
  Z reps=0,weighted=0,oriented=0,open=0,openw=0;
  for(int c=0;c<pow3[12];c++){
   if((c&511)==0&&sec()>242){
    printf("PARTIAL k=%d next_core=%d cap_admissible_mask_weight=%lld of %lld reps=%lld signed_trees=%lld unresolved_weight=%lld leaves(rank,cycle,four)=%lld,%lld,%lld\n",
           k,c,weighted,target[k],reps,oriented,openw,rankleaves,cycles,fourleaves);return 0;
   }
   int d[12],w=0,id[3]={};unsigned cs=0,ct=0;
   for(int j=0;j<12;j++){d[j]=c/pow3[j]%3;if(d[j]){w++;cs|=1u<<core[j];if(d[j]==2)ct|=1u<<core[j];}}
   if(w>k||w+9<k)continue;
   vector<pair<int,int>> stab;bool canon=true;
   // Compare (core support, core twos) first. Stabilizer may include
   // color negation, used ONLY before testing both signs of each lift.
   for(int g=0;g<6;g++){
    unsigned a=transf(cs,g),b=transf(ct,g);
    for(int f=0;f<2;f++){
     unsigned t=f?(a^b):b;
     if(a<cs||(a==cs&&t<ct)){canon=false;break;}
     if(a==cs&&t==ct)stab.push_back({g,f});
    }
    if(!canon)break;
   }
   if(!canon)continue;
   for(int t=0;t<3;t++)for(int j=0;j<10;j++)id[t]+=pow3[j]*d[group[t][j]];
   for(int i=0;i<=3;i++)for(int j=0;j<=3;j++){
    int h=k-w-i-j;if(h<0||h>3)continue;
    for(unsigned a=tab[id[0]][i];a;a&=a-1)for(unsigned b=tab[id[1]][j];b;b&=b-1)
     for(unsigned e=tab[id[2]][h];e;e&=e-1){
      int aa=__builtin_ctz(a),bb=__builtin_ctz(b),ee=__builtin_ctz(e);
      unsigned S=cs|on[0][aa]|on[1][bb]|on[2][ee],T=ct|two[0][aa]|two[1][bb]|two[2][ee];
      bool key=true;int st=0;bool same=false;
      for(auto [g,f]:stab){
       unsigned x=transf(S,g),y=transf(T,g);if(f)y^=x;
       if(x<S||(x==S&&y<T)){key=false;break;}
       if(x==S&&y==T){st++;same|=bool(f);}
      }
      if(!key)continue;
      int orbit=12/st;weighted+=orbit;reps++;
      Iv b0;Bits z;unsigned signs=0;
      for(int p=0;p<M;p++){
       auto &r=row[p];int v=__builtin_popcount(r.p&S)-__builtin_popcount(r.m&S)
                +__builtin_popcount(r.p&T)-__builtin_popcount(r.m&T);
       ar[p]=v;b0[p]=(v%3+3)%3;if(!b0[p])z.set(p);
      }
      if(!full(z)){rootrank++;continue;}
      for(int p=0;p<N;p++)if((b0[Q[p][0]]-b0[Q[p][1]])%3)signs|=1u<<p;
      if(obstruction(z,signs,5)){rootlocal++;continue;}
      for(int sign=0;sign<(same?1:2);sign++){
       curS=S;curT=sign?(S^T):T;
       if(sign)for(int p=0;p<M;p++){
        auto &r=row[p];int v=__builtin_popcount(r.p&S)-__builtin_popcount(r.m&S)
                  +__builtin_popcount(r.p&curT)-__builtin_popcount(r.m&curT);
        ar[p]=v;b0[p]=(v%3+3)%3;
       }
       Xv lo,hi;lo.fill(-INF);hi.fill(INF);nodes=0;oriented++;
       if(!prove(b0,lo,hi,0)){
        if(open++<2)printf("OPEN k=%d support=%u twos=%u nodes=%d\n",k,curS,curT,nodes);
        openw+=same?orbit:orbit/2;
       }
      }
     }
   }
  }
  if(weighted!=target[k]){printf("ERROR cap census %lld expected %lld\n",weighted,target[k]);return 2;}
  printf("COMPLETE k=%d cap_admissible=%lld reps=%lld root_rank=%lld root_local=%lld signed_trees=%lld unresolved_masks=%lld leaves(rank,cycle,four)=%lld,%lld,%lld balanced_open=%lld budget_open=%lld elapsed=%.2f\n",
         k,weighted,reps,rootrank,rootlocal,oriented,openw,rankleaves,cycles,fourleaves,balanced,cutoffs,sec());fflush(stdout);
 }
}
'''
for key,val in {
    'A':A,'Q':Q,'G':G,'CORE':core,'GROUP':group,'TIP':tips,
    'CJ':[[A[i][j] for j in J] for i in rr],
    'CK':[[A[i][j] for j in other+tip] for i in rr],
    'CQ':qr,'SIDE':side,
    'HIST':[1,6,114,1280,10914,74160,419032,1958274,7559538,23978918,62262558,131774490,226420194,314094528,348431916,304699182,205887204,104356386,37749806,8948094,1187136,60960]
}.items():
    src=src.replace('@'+key,init(val))
with tempfile.TemporaryDirectory(prefix='hive_join_') as tmp:
    exe=str(Path(tmp)/'run')
    cc=shutil.which('g++') or shutil.which('clang++')
    b=subprocess.run([cc,'-x','c++','-','-std=c++17','-O3','-march=native','-o',exe],
                     input=src,text=True,capture_output=True,timeout=35)
    if b.returncode:
        print(b.stderr[:3000])
    else:
        subprocess.run([exe],check=True,timeout=257)
```
