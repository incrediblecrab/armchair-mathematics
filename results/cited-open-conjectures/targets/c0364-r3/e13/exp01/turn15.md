```python
import itertools, subprocess, shutil, tempfile
from pathlib import Path

# Join the three corner tables before doing any full-matrix work. At each
# fixed core, cache rank obstructions for whole sets of third-tip choices.
# A real deformation supported even on a single missing pivot suffices:
# fast signed elimination is exact, with modular fallback on coefficient growth.
V=[(i,j) for i in range(9) for j in range(9-i)]
I=[v for v in V if min(*v,8-sum(v))>0]
bar=[(i-1,j-1,7-i-j) for i,j in I]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(v):
    return {(v[0]+a,v[1]+b) for a,b in D}&set(V)
E=[(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
A=[[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in I] for v,w in E]
Q=[]
for i,j in I:
    e=[E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
QA=[[A[e[0]][j]-A[e[1]][j] for j in range(21)] for e in Q]
G=[[bar.index(tuple(b[l] for l in p)) for b in bar] for p in itertools.permutations(range(3))]
rot=[[bar.index(b[t:]+b[:t]) for b in bar] for t in range(3)]
core=[j for j,b in enumerate(bar) if max(b)<4]
J=[j for j,b in enumerate(bar) if b[0]>=3]
tip=[j for j,b in enumerate(bar) if b[0]>=4]
rr=[i for i in range(84) if any(A[i][j] for j in J)]
K=sorted({j for i in rr for j,c in enumerate(A[i]) if c})
other=[j for j in K if j not in tip]
grp=[[core.index(rot[t][j]) for j in other] for t in range(3)]
tips=[[rot[t][j] for j in tip] for t in range(3)]
qr,side=[],[]
for e,v in zip(Q,QA):
    if not any(x and j not in K for j,x in enumerate(v)) and set(rr)&set(e):
        qr.append([v[j] for j in other+tip])
        side.append([sum(1<<rr.index(i) for i in e[z::2] if i in rr) for z in (0,1)])
def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(t) for t in x)+'}'

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=uint64_t;using Z=long long;
constexpr int N=21,M=84,P=2147483647,inf=10000000;
int A[M][N]=@A@,Q[N][6]=@Q@,G[6][N]=@G@,C[12]=@C@,K[3][10]=@K@,J[3][3]=@J@;
int CJ[33][6]=@CJ@,CK[33][13]=@CK@,CQ[8][13]=@CQ@;
U side[8][2]=@SIDE@;
using Iv=array<int,M>;using Xv=array<int,N>;
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
int pw[13],iv[127],wt[27];unsigned opt[59049][4],on[3][27],two[3][27];U cm[6];
bool cap(U z,unsigned signs){
 for(U c:cm)if(!(z&c))return false;
 int m[6][6]={},rk=0;
 for(U a=z;a;a&=a-1){
  int i=__builtin_ctzll(a),x[6];for(int j=0;j<6;j++)x[j]=(CJ[i][j]+127)%127;
  for(int j=0;j<6;j++)if(x[j]){
   if(!m[j][j]){if(++rk==6)break;int f=iv[x[j]];for(int l=j;l<6;l++)m[j][l]=x[l]*f%127;break;}
   int f=127-x[j];for(int l=j;l<6;l++)x[l]=(x[l]+f*m[j][l])%127;
  }
  if(rk==6)break;
 }
 if(rk<6)return false;
 int t=-1,best=0;
 for(unsigned a=signs;a;a&=a-1){
  int j=__builtin_ctz(a),p=__builtin_popcountll(z&side[j][0]),n=__builtin_popcountll(z&side[j][1]);
  if(p&&n&&8*min(p,n)+p+n>best){t=j;best=8*min(p,n)+p+n;}
 }
 if(t<0)return true;signs^=1u<<t;
 return cap(z&~side[t][0],signs)||cap(z&~side[t][1],signs);
}
void atlas(){
 pw[0]=1;for(int j=1;j<=12;j++)pw[j]=3*pw[j-1];
 for(int i=1;i<127;i++)for(int j=1;j<127;j++)if(i*j%127==1)iv[i]=j;
 for(int i=0;i<33;i++)for(int j=0;j<6;j++)if(CJ[i][j])cm[j]|=U(1)<<i;
 int low[27][41]={},count=0;
 for(int h=0;h<27;h++)for(int j=0;j<3;j++){
  int x=h/pw[j]%3;wt[h]+=x!=0;
  for(int t=0;t<3;t++){if(x)on[t][h]|=1u<<J[t][j];if(x==2)two[t][h]|=1u<<J[t][j];}
  for(int i=0;i<41;i++)low[h][i]+=(i<33?CK[i][10+j]:CQ[i-33][10+j])*x;
 }
 for(int c=0;c<59049;c++){
  int b[41]={};for(int j=0;j<10;j++)for(int i=0;i<41;i++)b[i]+=(i<33?CK[i][j]:CQ[i-33][j])*(c/pw[j]%3);
  for(int h=0;h<27;h++){
   U z=0;unsigned signs=0;
   for(int i=0;i<33;i++)if((b[i]+low[h][i])%3==0)z|=U(1)<<i;
   for(int j=0;j<8;j++)if((b[33+j]+low[h][33+j])%3)signs|=1u<<j;
   if(cap(z,signs)){opt[c][wt[h]]|=1u<<h;count++;}
  }
 }
 if(count!=828571)abort();
}
struct B{U a=0,b=0;
 void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 bool has(int i)const{return i<64?(a>>i&1):(b>>(i-64)&1);}
 B operator&(B x)const{return {a&x.a,b&x.b};}
 B operator|(B x)const{return {a|x.a,b|x.b};}
 B operator-(B x)const{return {a&~x.a,b&~x.b};}
 bool any()const{return a||b;}
 bool operator==(B x)const{return a==x.a&&b==x.b;}
 int pop(){if(a){int i=__builtin_ctzll(a);a&=a-1;return i;}int i=__builtin_ctzll(b);b&=b-1;return i+64;}
};
struct Row{int n=0,j[4],c[4];unsigned p=0,m=0;} row[M];
B cols[N],sites[N][2];
struct Res{bool ok;B force;};
struct Memo{B z;Res r;bool valid=false;} memo[1<<18];
int inverse(int x){
 if(x==1||x==P-1)return x;
 Z a=x,b=1;for(int e=P-2;e;e/=2,a=a*a%P)if(e&1)b=b*a%P;return b;
}
Res slow(B z){
 int m[N][2*N]={},at[N]={},rk=0;unsigned mov=0;
 while(z.any()){
  int i=z.pop(),x[2*N]={};auto&r=row[i];
  for(int t=0;t<r.n;t++)x[r.j[t]]=r.c[t]>0?1:P-1;
  bool dep=true;
  for(int j=0;j<N;j++)if(x[j]){
   if(!m[j][j]){
    at[j]=i;x[N+j]=1;int f=inverse(x[j]);for(int l=j;l<2*N;l++)if(x[l])m[j][l]=Z(x[l])*f%P;
    rk++;dep=false;break;
   }
   int f=x[j];for(int l=j;l<2*N;l++)if(m[j][l]){x[l]-=int(Z(f)*m[j][l]%P);if(x[l]<0)x[l]+=P;}
  }
  if(dep)for(int j=0;j<N;j++)if(x[N+j])mov|=1u<<j;
  if(rk==N&&mov==((1u<<N)-1))break;
 }
 Res out{rk==N,{}};if(out.ok)for(int j=0;j<N;j++)if(!(mov>>j&1))out.force.add(at[j]);return out;
}
// Two bitplanes encode a row of [A | basis labels] over the INTEGERS,
// provided coefficients stay in {-1,0,1}. On overflow start again mod P.
Res calc(B z){
 for(B c:cols)if(!(c&z).any())return {false,{}};
 constexpr U mask=(U(1)<<N)-1;
 U pos[N]={},neg[N]={},mov=0;int at[N]={},rk=0;B zz=z;
 while(zz.any()){
  int i=zz.pop();U p=row[i].p,m=row[i].m;
  for(;;){
   U v=(p|m)&mask;
   if(!v){mov|=(p|m)>>N;break;}
   int j=__builtin_ctzll(v);U bit=U(1)<<j;
   if(!pos[j]){
    p|=bit<<N;if(m&bit)swap(p,m);
    pos[j]=p;neg[j]=m;at[j]=i;rk++;break;
   }
   U a=pos[j],b=neg[j];if(p&bit)swap(a,b);
   if((a&p)||(b&m))return slow(z);
   U cancel=(p&b)|(m&a);p=(p|a)&~cancel;m=(m|b)&~cancel;
  }
  if(rk==N&&mov==mask)break;
 }
 Res out{rk==N,{}};if(out.ok)for(int j=0;j<N;j++)if(!(mov>>j&1))out.force.add(at[j]);return out;
}
Res rankinfo(B z){
 U h=z.a^(z.b*0x9e3779b97f4a7c15ull);h^=h>>31;h*=0xbf58476d1ce4e5b9ull;
 auto &c=memo[(h^(h>>32))&((1<<18)-1)];
 if(c.valid&&c.z==z)return c.r;
 Res r=calc(z);c={z,r,true};return r;
}
Iv ar;int hits,calls;unsigned S,T;Xv wits[4];
void dfs(const Iv&s,Xv l,Xv u,int limit){
 if(hits==4||++calls>limit)return;
 for(bool again=true;again;){
  again=false;
  for(int i=0;i<M;i++){
   auto&r=row[i];int mx=s[i];for(int t=0;t<r.n;t++)mx+=r.c[t]>0?u[r.j[t]]:-l[r.j[t]];
   if(mx<0)return;
   for(int t=0;t<r.n;t++){
    int j=r.j[t];
    if(r.c[t]>0&&l[j]<u[j]-mx){l[j]=u[j]-mx;again=true;}
    if(r.c[t]<0&&u[j]>l[j]+mx){u[j]=l[j]+mx;again=true;}
   }
  }
 }
 int t=-1;for(int j=0;j<N;j++)if(l[j]<u[j]&&(t<0||u[j]-l[j]<u[t]-l[t]))t=j;
 if(t<0){
  for(int i=0;i<M;i++){int v=s[i];for(int j=0;j<N;j++)v+=A[i][j]*l[j];if(v<0)abort();}
  for(int a=0;a<hits;a++)if(wits[a]==l)abort();
  wits[hits++]=l;return;
 }
 int b=u[t];for(int v=l[t];v<=b&&hits<4&&calls<=limit;v++){l[t]=u[t]=v;dfs(s,l,u,limit);}
}
bool four(const Iv&b,int low,int high,int limit){
 Iv s;for(int i=0;i<M;i++){if((b[i]-ar[i])%3)abort();s[i]=(b[i]-ar[i])/3;}
 Xv l,u;l.fill(low);u.fill(high);hits=calls=0;dfs(s,l,u,limit);return hits==4;
}
Z rl,bl,fl,op,rankbad,forcebad,signedtrees,weighted,reps;int nodes;
bool prove(Iv b,Xv l,Xv u,B required,int depth){
 if(++nodes>45000||depth>120)return false;
 B prev;bool first=true;
 for(int round=0;;round++){
  if(round>120)return false;
  for(int j=0;j<N;j++)for(int t=0;t<6;t+=2){
   int a=Q[j][t],e=Q[j][t+1];
   if(required.has(a))u[j]=min(u[j],-b[e]);
   if(required.has(e))l[j]=max(l[j],b[a]);
   if(l[j]>u[j]){bl++;return true;}
  }
  bool fix=false;
  for(int pass=0;pass<M;pass++){
   bool change=false;
   for(int j=0;j<N;j++)if(l[j]!=-inf||u[j]!=inf)for(int t=0;t<6;t+=2){
    int a=Q[j][t],e=Q[j][t+1];
    if(l[j]!=-inf&&b[a]<b[e]+l[j]){b[a]=b[e]+l[j];change=true;}
    if(u[j]!=inf&&b[e]<b[a]-u[j]){b[e]=b[a]-u[j];change=true;}
    if(b[e]>100000||b[a]>100000)return false;
   }
   if(!change){fix=true;break;}
  }
  if(!fix){bl++;return true;}
  B z;for(int i=0;i<M;i++)if(!b[i])z.add(i);
  if((required-z).any()){bl++;return true;}
  if(!first&&prev==z)break;prev=z;first=false;
  Res r=rankinfo(z);if(!r.ok){rl++;return true;}
  required=required|r.force;
 }
 if(four(b,0,1,75)||four(b,-1,2,350)){fl++;return true;}
 int best=-1,bj=-1,bp=0;
 for(int j=0;j<N;j++){
  int v[3];for(int t=0;t<3;t++)v[t]=b[Q[j][2*t]]-b[Q[j][2*t+1]];
  int low=min({v[0],v[1],v[2]}),up=max({v[0],v[1],v[2]});if(low==up)continue;
  if((up-low)%3)abort();
  for(int p:{low,up-3,v[1],v[1]-3})if(p>=low&&p<up){
   int a=0,e=0,g=0,h=0;
   for(int t=0;t<3;t++)if(v[t]>p){a+=!b[Q[j][2*t+1]];g+=min(4,(v[t]-p)/3);}
    else{e+=!b[Q[j][2*t]];h+=min(4,(p+3-v[t])/3);}
   int val=1000*min(a,e)+100*(a+e)+10*min(g,h)+g+h;
   if(val>best){best=val;bj=j;bp=p;}
  }
 }
 if(bj<0){
  if(four(b,-3,4,16000)){fl++;return true;}
  printf("BALANCED third vertex candidate support=%u twos=%u b=",S,T);
  for(int x:b)printf("%d,",x);puts("");fflush(stdout);return false;
 }
 if(bp<l[bj]||bp+3>u[bj])abort();
 Xv v=u;v[bj]=bp;
 if(!prove(b,l,v,required,depth+1))return false;
 l[bj]=bp+3;return prove(b,l,u,required,depth+1);
}
unsigned perm(unsigned s,int g){
 unsigned r=0;while(s){int j=__builtin_ctz(s);s&=s-1;r|=1u<<G[g][j];}return r;
}
struct Core{int id[3],w;unsigned s,t;unsigned short stab;};
Core cores[45000];int nc=0;
void prepare(){
 for(int i=0;i<M;i++)for(int j=0;j<N;j++)if(A[i][j]){
  auto&r=row[i];int h=r.n++;r.j[h]=j;r.c[h]=A[i][j];(A[i][j]>0?r.p:r.m)|=1u<<j;cols[j].add(i);
 }
 for(int j=0;j<N;j++)for(int t=0;t<6;t++)sites[j][t%2].add(Q[j][t]);
 for(int c=0;c<pw[12];c++){
  Core x{};int d[12];for(int j=0;j<12;j++){d[j]=c/pw[j]%3;if(d[j]){x.w++;x.s|=1u<<C[j];if(d[j]==2)x.t|=1u<<C[j];}}
  bool canon=true;
  for(int g=0;g<6&&canon;g++){
   unsigned a=perm(x.s,g),b=perm(x.t,g);
   for(int f=0;f<=1;f++){unsigned v=f?(a^b):b;
    if(a<x.s||(a==x.s&&v<x.t)){canon=false;break;}
    if(a==x.s&&v==x.t)x.stab|=1u<<(2*g+f);
   }
  }
  if(!canon)continue;
  for(int t=0;t<3;t++)for(int j=0;j<10;j++)x.id[t]+=pw[j]*d[K[t][j]];
  cores[nc++]=x;
 }
 if(nc!=44908)abort();
}
Z target[22]=@HIST@;
int main(int argc,char**argv){
 atlas();prepare();
 for(int arg=1;arg<argc;arg++){
  int k=atoi(argv[arg]);weighted=reps=signedtrees=rl=bl=fl=op=rankbad=forcebad=0;
  for(int h=0;h<nc;h++){
   auto& c=cores[h];if(c.w>k||c.w+9<k)continue;
   if(sec()>238){
    printf("PARTIAL k=%d next_core_index=%d cap_admissible_weight=%lld of %lld reps=%lld signed_trees=%lld unresolved_weight=%lld\n",
           k,h,weighted,target[k],reps,signedtrees,op);return 0;
   }
   for(int u=0;u<4;u++)for(int v=0;v<4;v++){
    int w=k-c.w-u-v;if(w<0||w>3)continue;
    for(unsigned a=opt[c.id[0]][u];a;a&=a-1)for(unsigned b=opt[c.id[1]][v];b;b&=b-1){
     int aa=__builtin_ctz(a),bb=__builtin_ctz(b);
     unsigned s0=c.s|on[0][aa]|on[1][bb],t0=c.t|two[0][aa]|two[1][bb];
     for(unsigned d=opt[c.id[2]][w];d;d&=d-1){
      int dd=__builtin_ctz(d);S=s0|on[2][dd];T=t0|two[2][dd];
      unsigned orig=T;int st=1;bool same=false,key=true;
      for(unsigned p=c.stab&~1u;p;p&=p-1){
       int g=__builtin_ctz(p)/2,f=__builtin_ctz(p)%2;unsigned x=perm(S,g),y=perm(T,g);if(f)y^=x;
       if(x<S||(x==S&&y<T)){key=false;break;}
       if(x==S&&y==T){st++;same|=bool(f);}
      }
      if(!key)continue;
      int mul=12/st;weighted+=mul;reps++;
      Iv b0;B z;
      for(int i=0;i<M;i++){auto&r=row[i];
       ar[i]=__builtin_popcount(r.p&S)-__builtin_popcount(r.m&S)+__builtin_popcount(r.p&T)-__builtin_popcount(r.m&T);
       b0[i]=(ar[i]%3+3)%3;if(!b0[i])z.add(i);
      }
      Res r=rankinfo(z);
      if(!r.ok){rankbad++;continue;}
      bool bad=false;
      for(int j=0;j<N;j++)if((r.force&sites[j][0]).any()&&(r.force&sites[j][1]).any()){
       if((b0[Q[j][0]]-b0[Q[j][1]])%3){bad=true;break;}
       for(int t=0;t<6;t++)if(r.force.has(Q[j][t])&&!z.has(Q[j][t^1])){bad=true;break;}
       if(bad)break;
      }
      if(bad){forcebad++;continue;}
      for(int f=0;f<(same?1:2);f++){
       if(f){T=S^orig;for(int i=0;i<M;i++){auto&r=row[i];
        ar[i]=3*(__builtin_popcount(r.p&S)-__builtin_popcount(r.m&S))-ar[i];b0[i]=(ar[i]%3+3)%3;}}
       Xv l,u;l.fill(-inf);u.fill(inf);nodes=0;signedtrees++;
       if(!prove(b0,l,u,r.force,0)){if(!op)printf("OPEN k=%d S=%u T=%u nodes=%d\n",k,S,T,nodes);op+=same?mul:mul/2;}
      }
     }
    }
   }
  }
  if(weighted!=target[k]){printf("CENSUS ERROR %lld vs %lld\n",weighted,target[k]);abort();}
  printf("COMPLETE k=%d cap_weight=%lld reps=%lld rank_bad=%lld forced_bad=%lld signed_trees=%lld leaves(rank,balance,four)=%lld,%lld,%lld unresolved_weight=%lld elapsed=%.2f\n",
         k,weighted,reps,rankbad,forcebad,signedtrees,rl,bl,fl,op,sec());fflush(stdout);
 }
}
'''
for key,val in {'A':A,'Q':Q,'G':G,'C':core,'K':grp,'J':tips,
                'CJ':[[A[i][j] for j in J] for i in rr],
                'CK':[[A[i][j] for j in other+tip] for i in rr],
                'CQ':qr,'SIDE':side,
                'HIST':[1,6,114,1280,10914,74160,419032,1958274,7559538,23978918,62262558,131774490,226420194,314094528,348431916,304699182,205887204,104356386,37749806,8948094,1187136,60960]}.items():
    src=src.replace('@'+key+'@',init(val))
with tempfile.TemporaryDirectory(prefix='hive_dense_') as wd:
    exe=str(Path(wd)/'search')
    b=subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-x','c++','-','-std=c++17',
                      '-O3','-march=native','-o',exe],input=src,text=True,capture_output=True,timeout=32)
    if b.returncode:
        print(b.stderr[-3000:])
    else:
        subprocess.run([exe,'19','18','17','16','15','14','13','12','11'],check=True,timeout=253)
```
