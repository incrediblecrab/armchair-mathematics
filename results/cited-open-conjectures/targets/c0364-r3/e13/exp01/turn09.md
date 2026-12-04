```python
import itertools, hashlib, os, shutil, subprocess, tempfile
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
    e=[E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
G=[[bar.index(tuple(b[l] for l in p)) for b in bar] for p in itertools.permutations(range(3))]
rot=[[bar.index(b[t:]+b[:t]) for b in bar] for t in range(3)]
core=[j for j,b in enumerate(bar) if max(b)<4]
J=[j for j,b in enumerate(bar) if b[0]>=3]
tip=[j for j,b in enumerate(bar) if b[0]>=4]
rr=[i for i in range(84) if any(A[i][j] for j in J)]
K=sorted({j for i in rr for j,c in enumerate(A[i]) if c})
other=[j for j in K if j not in tip]
group=[[core.index(rot[t][j]) for j in other] for t in range(3)]
tips=[[rot[t][j] for j in tip] for t in range(3)]
QA=[[A[e[0]][j]-A[e[1]][j] for j in range(21)] for e in Q]
owner=[]
for row in A+QA:
    tt=[t for t in range(3) if any(row[j] for j in tips[t])]
    assert len(tt)<=1
    owner.append(tt[0] if tt else 3)
qr,side=[],[]
for e,v in zip(Q,QA):
    if not any(x and j not in K for j,x in enumerate(v)) and set(rr)&set(e):
        qr.append([v[j] for j in other+tip])
        side.append([sum(1<<rr.index(i) for i in e[z::2] if i in rr) for z in (0,1)])
def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(t) for t in x)+'}'

# New pruning: a rank cut meeting the eligible rows just once forces that
# row to be tight. Propagate this through all six incident edge patterns.
# Do this ALSO on partial assignments of corner digits: one failure can
# discard the Cartesian product of the remaining tip tables.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;
using U=uint64_t;using Z=long long;
constexpr int N=21,M=84,P=2147483647,inf=10000000;
int A[M][N]=@A@,Q[N][6]=@Q@,QA[N][N]=@QA@,G[6][N]=@G@;
int core[12]=@CORE@,tips[3][3]=@TIPS@,grp[3][10]=@GROUP@,owner[105]=@OWNER@;
int CJ[33][6]=@CJ@,CK[33][13]=@CK@,CQ[8][13]=@CQ@;
U side[8][2]=@SIDE@;
using Iv=array<int,M>;using Xv=array<int,N>;
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
int pw[13],iv[127];U cm[6];unsigned tab[59049];
bool capok(U z,unsigned signs){
 for(U c:cm)if(!(z&c))return false;
 int b[6][6]={},rk=0;
 for(U a=z;a;a&=a-1){
  int i=__builtin_ctzll(a),x[6];for(int j=0;j<6;j++)x[j]=(CJ[i][j]+127)%127;
  for(int j=0;j<6;j++)if(x[j]){
   if(!b[j][j]){
    if(++rk==6)break;
    int f=iv[x[j]];for(int l=j;l<6;l++)b[j][l]=x[l]*f%127;
    break;
   }
   int f=127-x[j];for(int l=j;l<6;l++)x[l]=(x[l]+f*b[j][l])%127;
  }
  if(rk==6)break;
 }
 if(rk<6)return false;
 int t=-1,best=0;
 for(unsigned a=signs;a;a&=a-1){
  int j=__builtin_ctz(a),p=__builtin_popcountll(z&side[j][0]),m=__builtin_popcountll(z&side[j][1]);
  if(p&&m&&8*min(p,m)+p+m>best){best=8*min(p,m)+p+m;t=j;}
 }
 if(t<0)return true;
 signs^=1u<<t;
 return capok(z&~side[t][0],signs)||capok(z&~side[t][1],signs);
}
int addtip[3][27][105],tw[27];unsigned son[3][27],stwo[3][27];
void captables(){
 for(int i=1;i<127;i++)for(int j=1;j<127;j++)if(i*j%127==1)iv[i]=j;
 for(int i=0;i<33;i++)for(int j=0;j<6;j++)if(CJ[i][j])cm[j]|=U(1)<<i;
 int low[41][27]={},hits=0;
 for(int h=0;h<27;h++)for(int j=0;j<3;j++){
  int x=h/pw[j]%3;tw[h]+=x!=0;
  for(int t=0;t<3;t++){
   int l=tips[t][j];if(x)son[t][h]|=1u<<l;if(x==2)stwo[t][h]|=1u<<l;
   for(int i=0;i<105;i++)addtip[t][h][i]+=(i<M?A[i][l]:QA[i-M][l])*x;
  }
  for(int i=0;i<41;i++)low[i][h]+=(i<33?CK[i][10+j]:CQ[i-33][10+j])*x;
 }
 for(int c=0;c<59049;c++){
  int base[41]={};
  for(int j=0;j<10;j++)for(int i=0;i<41;i++)base[i]+=(i<33?CK[i][j]:CQ[i-33][j])*(c/pw[j]%3);
  for(int h=0;h<27;h++){
   U z=0;unsigned signs=0;
   for(int i=0;i<33;i++)if((base[i]+low[i][h])%3==0)z|=U(1)<<i;
   for(int i=0;i<8;i++)if((base[33+i]+low[33+i][h])%3)signs|=1u<<i;
   if(capok(z,signs)){tab[c]|=1u<<h;hits++;}
  }
 }
 if(hits!=828571)abort();
}
struct B{U a=0,b=0;
 void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 bool has(int i)const{return i<64?(a>>i&1):(b>>(i-64)&1);}
 bool any()const{return a||b;}
 bool single()const{return a?(!b&&!(a&(a-1))):(b&&!(b&(b-1)));}
 B operator&(B x)const{return {a&x.a,b&x.b};}
 B operator|(B x)const{return {a|x.a,b|x.b};}
 B operator-(B x)const{return {a&~x.a,b&~x.b};}
 bool operator==(B x)const{return a==x.a&&b==x.b;}
};
constexpr B ALL{~U(0),(U(1)<<20)-1};
struct Row{int n=0,j[4],c[4];unsigned p=0,m=0;} row[M];
B col[N],edge[N],spread[N][64];int ed[N][6],nlow[N];vector<B> cuts;
struct Trans{unsigned char u=0,f=0;};Trans lut[N][2][64][64];
void setup(){
 for(int i=0;i<M;i++)for(int j=0;j<N;j++)if(A[i][j]){
  auto&r=row[i];int k=r.n++;r.j[k]=j;r.c[k]=A[i][j];(A[i][j]>0?r.p:r.m)|=1u<<j;col[j].add(i);
 }
 for(B c:col)cuts.push_back(c);
 for(int j=0;j<N;j++)for(int h=0;h<j;h++)if((col[j]&col[h]).any())for(int f:{1,-1}){
  B c;for(int i=0;i<M;i++)if(A[i][j]+f*A[i][h])c.add(i);cuts.push_back(c);
 }
 for(int j=0;j<N;j++){
  copy(Q[j],Q[j]+6,ed[j]);sort(ed[j],ed[j]+6);
  for(int k=0;k<6;k++){edge[j].add(ed[j][k]);nlow[j]+=ed[j][k]<64;}
  for(int s=0;s<64;s++)for(int k=0;k<6;k++)if(s>>k&1)spread[j][s].add(ed[j][k]);
  for(int ch=0;ch<=1;ch++)for(int u=0;u<64;u++)for(int f=0;f<64;f++){
   int nu=0,nf=63;bool any=false;
   for(int t=u;;t=(t-1)&u){
    if((t&f)==f){
     B x=spread[j][t];int p=0,m=0;
     for(int k=0;k<3;k++){p|=int(x.has(Q[j][2*k]))<<k;m|=int(x.has(Q[j][2*k+1]))<<k;}
     if(!p||!m||(!ch&&p==m)){nu|=t;nf&=t;any=true;}
    }
    if(!t)break;
   }
   lut[j][ch][u][f]={(unsigned char)nu,(unsigned char)(any?nf:64)};
  }
 }
}
int pack(B x,int j){
#if defined(__BMI2__) && defined(__x86_64__)
 return int(_pext_u64(x.a,edge[j].a)|(_pext_u64(x.b,edge[j].b)<<nlow[j]));
#else
 int v=0;for(int k=0;k<6;k++)v|=int(x.has(ed[j][k]))<<k;return v;
#endif
}
bool filter(B&z,B&f,unsigned ch){
 for(int pass=0;;pass++){
  B old=z,of=f;
  for(B c:cuts){
   B t=c&z;if(!t.any())return false;
   if(t.single())f=f|t;
  }
  for(int j=0;j<N;j++)if((edge[j]&f).any()){
   int a=pack(z,j),b=pack(f,j);
   auto v=lut[j][(ch>>j)&1][a][b];
   if(v.f==64)return false;
   z=z-spread[j][a^v.u];f=f|spread[j][v.f];
  }
  if((f-z).any())return false;
  if(z==old&&f==of)return true;
 }
}
int inv(int k){
 if(k==1||k==P-1)return k;
 Z x=k,y=1;for(int e=P-2;e;e/=2,x=x*x%P)if(e&1)y=y*x%P;return y;
}
struct Cache{B z;int result=0;} cache[1<<18];
bool rankexact(B z){
 U h=z.a^(z.b*0x9e3779b97f4a7c15ull);h^=h>>31;h*=0xbf58476d1ce4e5b9ull;
 auto &c=cache[(h^(h>>32))&((1<<18)-1)];
 if(c.result&&c.z==z)return c.result>0;
 int mat[N][N]={},rk=0;
 for(int k=0;k<2;k++)for(U s=k?z.b:z.a;s;s&=s-1){
  int i=64*k+__builtin_ctzll(s),x[N]={};auto&r=row[i];
  for(int t=0;t<r.n;t++)x[r.j[t]]=r.c[t]>0?1:P-1;
  for(int j=0;j<N;j++)if(x[j]){
   if(!mat[j][j]){
    if(++rk==N){c={z,1};return true;}
    int f=inv(x[j]);for(int l=j;l<N;l++)if(x[l])mat[j][l]=Z(x[l])*f%P;
    break;
   }
   int f=x[j];for(int l=j;l<N;l++)if(mat[j][l]){x[l]-=Z(f)*mat[j][l]%P;if(x[l]<0)x[l]+=P;}
  }
 }
 c={z,-1};return false;
}
int wn,wc;Xv wits[4];Iv ar;
void offsets(const Iv&s,Xv l,Xv u,int limit){
 if(wn>=4||++wc>limit)return;
 for(bool change=true;change;){
  change=false;
  for(int i=0;i<M;i++){
   auto&r=row[i];int mx=s[i];
   for(int t=0;t<r.n;t++)mx+=r.c[t]>0?u[r.j[t]]:-l[r.j[t]];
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
  for(int j=0;j<wn;j++)if(wits[j]==l)abort();
  wits[wn++]=l;return;
 }
 int b=u[t];for(int v=l[t];v<=b&&wn<4&&wc<=limit;v++){l[t]=u[t]=v;offsets(s,l,u,limit);}
}
bool four(const Iv&s,int a,int b,int lim){
 Xv l,u;l.fill(a);u.fill(b);wn=wc=0;offsets(s,l,u,lim);return wn==4;
}
Z prunes[4],trees,rankleaf,bal,fl,opens,raw,cores;int nodes,balancedopen;unsigned curS,curT;
bool prove(Iv b,Xv l,Xv u,B eligible,B forced,unsigned ch,int depth){
 if(++nodes>45000||depth>120)return false;
 for(int pass=0;;pass++){
  if(pass>150)return false;
  for(int i=0;i<M;i++)if(!b[i]&&!eligible.has(i))b[i]=3;
  for(int j=0;j<N;j++)for(int t=0;t<6;t+=2){
   int a=Q[j][t],e=Q[j][t+1];
   if(forced.has(a))u[j]=min(u[j],-b[e]);
   if(forced.has(e))l[j]=max(l[j],b[a]);
   if(l[j]>u[j]){bal++;return true;}
  }
  bool fix=false;
  for(int it=0;it<M;it++){
   bool change=false;
   for(int j=0;j<N;j++)if(l[j]!=-inf||u[j]!=inf)for(int t=0;t<6;t+=2){
    int a=Q[j][t],e=Q[j][t+1];
    if(l[j]!=-inf&&b[a]<b[e]+l[j]){b[a]=b[e]+l[j];change=true;}
    if(u[j]!=inf&&b[e]<b[a]-u[j]){b[e]=b[a]-u[j];change=true;}
    if(b[a]>100000||b[e]>100000)return false;
   }
   if(!change){fix=true;break;}
  }
  if(!fix){bal++;return true;}
  B z;for(int i=0;i<M;i++)if(!b[i])z.add(i);
  if((forced-z).any()){bal++;return true;}
  B f=forced;
  if(!filter(z,f,ch)){bal++;return true;}
  if(z==eligible&&f==forced)break;
  eligible=z;forced=f;
 }
 if(!rankexact(eligible)){rankleaf++;return true;}
 Iv s;for(int i=0;i<M;i++){if((b[i]-ar[i])%3)abort();s[i]=(b[i]-ar[i])/3;}
 if(four(s,0,1,80)||four(s,-1,2,400)){fl++;return true;}
 int best=-1,bj=-1,bp=0;
 for(int j=0;j<N;j++){
  int v[3];for(int t=0;t<3;t++)v[t]=b[Q[j][2*t]]-b[Q[j][2*t+1]];
  int low=min({v[0],v[1],v[2]}),up=max({v[0],v[1],v[2]});
  if(low==up)continue;
  if((up-low)%3)abort();
  for(int p:{low,up-3,low+3*((up-low)/6),v[1],v[1]-3})if(p>=low&&p<up){
   int a=0,e=0,g=0,h=0;
   for(int t=0;t<3;t++){
    if(v[t]>p){a+=!b[Q[j][2*t+1]];g+=min(4,(v[t]-p)/3);}
    else{e+=!b[Q[j][2*t]];h+=min(4,(p+3-v[t])/3);}
   }
   int score=1000*min(a,e)+100*(a+e)+10*min(g,h)+g+h;
   if(score>best){best=score;bj=j;bp=p;}
  }
 }
 if(bj<0){
  if(four(s,-3,4,20000)){fl++;return true;}
  if(balancedopen++<2){printf("BALANCED support=%u twos=%u s=",curS,curT);for(int a:s)printf("%d,",a);puts("");}
  return false;
 }
 if(bp<l[bj]||bp+3>u[bj])abort();
 Xv v=u;v[bj]=bp;
 if(!prove(b,l,v,eligible,forced,ch,depth+1))return false;
 l[bj]=bp+3;return prove(b,l,u,eligible,forced,ch,depth+1);
}
unsigned perm(unsigned s,int g){
 unsigned r=0;while(s){int j=__builtin_ctz(s);s&=s-1;r|=1u<<G[g][j];}return r;
}
int orderg[3],base[105];unsigned opts[3],charges[3][27];B bad[3][27];
void join(int dep,B z,B f,unsigned ch,unsigned S,unsigned T){
 int w=__builtin_popcount(S);if(w>19||w+3*(3-dep)<8)return;
 if((f-z).any()||!filter(z,f,ch)||!rankexact(z)){prunes[dep]++;return;}
 if(dep==3){
  for(int sign=0;sign<2;sign++){
   curS=S;curT=sign?(S^T):T;Iv b;
   for(int i=0;i<M;i++){auto&r=row[i];
    ar[i]=__builtin_popcount(r.p&S)-__builtin_popcount(r.m&S)
         +__builtin_popcount(r.p&curT)-__builtin_popcount(r.m&curT);
    b[i]=(ar[i]%3+3)%3;
   }
   Xv l,u;l.fill(-inf);u.fill(inf);nodes=0;trees++;
   if(!prove(b,l,u,z,f,ch,0)){
    if(opens<5)printf("OPEN support=%u twos=%u nodes=%d\n",S,curT,nodes);
    opens++;
   }
  }
  return;
 }
 int g=orderg[dep];
 for(unsigned m=opts[g];m;m&=m-1){int h=__builtin_ctz(m);
  join(dep+1,z-bad[g][h],f,ch|charges[g][h],S|son[g][h],T|stwo[g][h]);
 }
}
void summary(int begin,int next){
 printf("core_range=[%d,%d) canonical_contexts=%lld weighted_cap_join_all_supports=%lld "
        "structural_prunes_by_depth=%lld,%lld,%lld,%lld signed_trees=%lld "
        "leaves(rank,balance_or_tight_pattern,four)=%lld,%lld,%lld unresolved=%lld elapsed=%.2f\n",
        begin,next,cores,raw,prunes[0],prunes[1],prunes[2],prunes[3],trees,rankleaf,bal,fl,opens,sec());fflush(stdout);
}
int main(int argc,char**argv){
 int begin=argc>1?atoi(argv[1]):0,end=argc>2?atoi(argv[2]):531441;
 int seconds=argc>3?atoi(argv[3]):236;
 pw[0]=1;for(int i=1;i<=12;i++)pw[i]=3*pw[i-1];
 setup();captables();
 for(int c=begin;c<end;c++){
  if(sec()>seconds){summary(begin,c);return 0;}
  int d[12];unsigned S=0,T=0;
  for(int j=0;j<12;j++){d[j]=c/pw[j]%3;if(d[j])S|=1u<<core[j];if(d[j]==2)T|=1u<<core[j];}
  int st=0;bool canon=true;
  for(int g=0;g<6&&canon;g++){
   unsigned x=perm(S,g),y=perm(T,g);
   for(unsigned v:{y,x^y}){
    if(x<S||(x==S&&v<T)){canon=false;break;}
    if(x==S&&v==T)st++;
   }
  }
  if(!canon)continue;
  int prod=1;
  for(int g=0;g<3;g++){
   int id=0;for(int j=0;j<10;j++)id+=pw[j]*d[grp[g][j]];
   opts[g]=tab[id];prod*=__builtin_popcount(opts[g]);orderg[g]=g;
  }
  raw+=Z(prod)*(12/st);cores++;if(!prod)continue;
  sort(orderg,orderg+3,[](int a,int b){return __builtin_popcount(opts[a])<__builtin_popcount(opts[b]);});
  B z=ALL;unsigned ch=0;
  for(int g=0;g<3;g++)for(int h=0;h<27;h++){bad[g][h]={};charges[g][h]=0;}
  for(int i=0;i<105;i++){
   base[i]=0;for(int j=0;j<12;j++)base[i]+=(i<M?A[i][core[j]]:QA[i-M][core[j]])*d[j];
   int g=owner[i];
   if(g==3){
    if(base[i]%3){if(i<M){B e;e.add(i);z=z-e;}else ch|=1u<<(i-M);}
   }else for(unsigned m=opts[g];m;m&=m-1){
    int h=__builtin_ctz(m);
    if((base[i]+addtip[g][h][i])%3){if(i<M)bad[g][h].add(i);else charges[g][h]|=1u<<(i-M);}
   }
  }
  join(0,z,{},ch,S,T);
 }
 summary(begin,end);
}
'''
for key,val in {
    'A':A,'Q':Q,'QA':QA,'G':G,'CORE':core,'TIPS':tips,'GROUP':group,'OWNER':owner,
    'CJ':[[A[i][j] for j in J] for i in rr], 'CK':[[A[i][j] for j in other+tip] for i in rr],
    'CQ':qr,'SIDE':side
}.items():
    src=src.replace('@'+key+'@',init(val))
assert '@' not in src
# Private task-specific checkpoint, so subsequent time slices need not
# regenerate the verifier. Print hashes before using it again.
work=Path(tempfile.mkdtemp(prefix='rank8_thirds_'))
source=work/'verifier.cc'
exe=work/'verify'
source.write_text(src)
b=subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-std=c++17','-O3','-march=native',
                  str(source),'-o',str(exe)],capture_output=True,text=True,timeout=35)
if b.returncode:
    print(b.stderr[:3000])
else:
    print("checkpoint",work,"source_sha256",hashlib.sha256(source.read_bytes()).hexdigest(),
          "exe_sha256",hashlib.sha256(exe.read_bytes()).hexdigest(),flush=True)
    subprocess.run([str(exe),'0','531441','235'],check=True,timeout=251)
```
