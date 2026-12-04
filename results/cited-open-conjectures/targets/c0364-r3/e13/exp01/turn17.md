```python
import itertools, subprocess, shutil, tempfile, time, os, math
from pathlib import Path

V=[(i,j) for i in range(9) for j in range(9-i)]
I=[v for v in V if min(*v,8-sum(v))>0]
bar=[(i-1,j-1,7-i-j) for i,j in I]
D=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nb(v):
    return {(v[0]+a,v[1]+b) for a,b in D}&set(V)
E=[(v,w) for v in V for w in sorted(nb(v)) if v<w and len(nb(v)&nb(w))==2]
A=[[int(p in (v,w))-int(p in nb(v)&nb(w)) for p in I] for v,w in E]
Q=[]
for i,j in I:
    e=[E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
G=[[bar.index(tuple(b[l] for l in p)) for b in bar] for p in itertools.permutations(range(3))]
C=[j for j,b in enumerate(bar) if max(b)<4]
J=[[j for j,b in enumerate(bar) if b[t]>=4] for t in range(3)]
# The opposite-pair difference graph is a union of disjoint paths. Orient
# them consistently, to compute exact longest-path closure in two sweeps.
outgoing={e:(f,j) for j,q in enumerate(Q) for e,f in zip(q[1::2],q[::2])}
incoming={e for q in Q for e in q[::2]}
assert len(outgoing)==len(incoming)==63
order=[]
for e in set(range(84))-incoming:
    while e in outgoing:
        f,j=outgoing[e]
        order.append([e,f,j])
        e=f
assert len(order)==63
def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(t) for t in x)+'}'

# Stronger bulk test: enumerate all allowable local zero patterns in a
# two-rhombus-neighborhood subject to global rank coloops. At numerical
# leaves use bit-parallel Boolean propagation: fixing x_j decreases the
# maximum of each affected row by exactly one. A row reaching zero forces
# all its remaining positive/negative variables. Four distinct satisfying
# assignments are already a certificate; failure falls back to wider boxes.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;using U=uint64_t;using Z=long long;
constexpr int N=21,M=84,P=2147483647,inf=1000000;constexpr unsigned vars=(1u<<N)-1;
int A[M][N]=@A@,Q[N][6]=@Q@,G[6][N]=@G@,C[12]=@C@,J[3][3]=@J@,path[63][3]=@PATH@;
using I=array<int,M>;using X=array<int,N>;
struct B{U a=0,b=0;
 void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 bool has(int i)const{return i<64?(a>>i&1):(b>>(i-64)&1);}
 B operator&(B x)const{return {a&x.a,b&x.b};} B operator|(B x)const{return {a|x.a,b|x.b};}
 B operator-(B x)const{return {a&~x.a,b&~x.b};}
 B operator^(B x)const{return {a^x.a,b^x.b};}
 bool any()const{return a||b;}bool operator==(B x)const{return a==x.a&&b==x.b;}
 int pop(){if(a){int i=__builtin_ctzll(a);a&=a-1;return i;}int i=__builtin_ctzll(b);b&=b-1;return 64+i;}
};
constexpr B all{~U(0),(U(1)<<20)-1};
B pos[N],neg[N],col[N],edge[N],spread[N][64];unsigned rp[M],rn[M];int ed[N][6],low[N];
struct RR{B f;bool ok;};
int inv(int k){if(k==1||k==P-1)return k;Z a=k,b=1;for(int e=P-2;e;e/=2,a=a*a%P)if(e&1)b=b*a%P;return b;}
RR slow(B z){
 int m[N][2*N]={},at[N]={},rk=0;unsigned mov=0;
 while(z.any()){
  int i=z.pop(),x[2*N]={};unsigned s=rp[i]|rn[i];
  while(s){int j=__builtin_ctz(s);s&=s-1;x[j]=rp[i]>>j&1?1:P-1;}
  bool dep=true;
  for(int j=0;j<N;j++)if(x[j]){
   if(!m[j][j]){at[j]=i;x[N+j]=1;int f=inv(x[j]);for(int l=j;l<2*N;l++)if(x[l])m[j][l]=Z(x[l])*f%P;
    rk++;dep=false;break;}
   int f=x[j];for(int l=j;l<2*N;l++)if(m[j][l]){x[l]-=int(Z(f)*m[j][l]%P);if(x[l]<0)x[l]+=P;}
  }
  if(dep)for(int j=0;j<N;j++)if(x[N+j])mov|=1u<<j;
  if(rk==N&&mov==vars)break;
 }
 RR o{{},rk==N};if(o.ok)for(int j=0;j<N;j++)if(!(mov>>j&1))o.f.add(at[j]);return o;
}
RR calc(B z){
 for(B c:col)if(!(c&z).any())return {{},false};
 U p[N]={},m[N]={},mov=0;int at[N]={},rk=0;B zz=z;
 while(zz.any()){
  int i=zz.pop();U x=rp[i],y=rn[i];
  for(;;){
   U v=(x|y)&vars;if(!v){mov|=(x|y)>>N;break;}
   int j=__builtin_ctzll(v);U bit=U(1)<<j;
   if(!p[j]){x|=bit<<N;if(y&bit)swap(x,y);p[j]=x;m[j]=y;at[j]=i;rk++;break;}
   U a=p[j],b=m[j];if(x&bit)swap(a,b);if((a&x)||(b&y))return slow(z);
   U cancel=(x&b)|(y&a);x=(x|a)&~cancel;y=(y|b)&~cancel;
  }
  if(rk==N&&mov==vars)break;
 }
 RR o{{},rk==N};if(o.ok)for(int j=0;j<N;j++)if(!(mov>>j&1))o.f.add(at[j]);return o;
}
struct Cache{B z;RR r;bool valid=false;}cache[1<<18];
RR rc(B z){
 U h=z.a^(z.b*0x9e3779b97f4a7c15ull);h^=h>>31;h*=0xbf58476d1ce4e5b9ull;
 auto &c=cache[(h^(h>>32))&((1<<18)-1)];if(c.valid&&c.z==z)return c.r;
 auto r=calc(z);c={z,r,true};return r;
}
int pack(B x,int j){
#if defined(__BMI2__) && defined(__x86_64__)
 return int(_pext_u64(x.a,edge[j].a)|(_pext_u64(x.b,edge[j].b)<<low[j]));
#else
 int v=0;for(int k=0;k<6;k++)v|=int(x.has(ed[j][k]))<<k;return v;
#endif
}
struct L{unsigned char z,f;};L lut[N][2][64][64];
struct State{B z=all,f{};unsigned ch=0;};
bool close(State &s){
 for(;;){
  if((s.f-s.z).any())return false;
  auto r=rc(s.z);if(!r.ok)return false;s.f=s.f|r.f;B old=s.z;
  for(;;){
   B f=s.f,z=s.z;
   for(int j=0;j<N;j++)if((edge[j]&s.f).any()){
    int a=pack(s.z,j),b=pack(s.f,j);L l=lut[j][s.ch>>j&1][a][b];if(l.f==64)return false;
    s.z=s.z-spread[j][a^l.z];s.f=s.f|spread[j][l.f];
   }
   if(s.f==f&&s.z==z)break;
  }
  if(s.z==old)return true;
 }
}
State merge(State a,State b){return {a.z&b.z,a.f|b.f,a.ch|b.ch};}
unsigned on[3][27],two[3][27];int wt[27],pw[13],owner[105],tipadd[3][27][105],F[105][N],pcount[M];
struct Row{int n=0,j[4],c[4];}rw[M];
void setup(){
 pw[0]=1;for(int j=0;j<12;j++)pw[j+1]=3*pw[j];
 for(int i=0;i<M;i++)for(int j=0;j<N;j++)if((F[i][j]=A[i][j])){
  (A[i][j]>0?rp[i]:rn[i])|=1u<<j;(A[i][j]>0?pos[j]:neg[j]).add(i);col[j].add(i);
  pcount[i]+=A[i][j]>0;auto&r=rw[i];int t=r.n++;r.j[t]=j;r.c[t]=A[i][j];
 }
 for(int j=0;j<N;j++){
  copy(Q[j],Q[j]+6,ed[j]);sort(ed[j],ed[j]+6);
  for(int t=0;t<6;t++){edge[j].add(ed[j][t]);low[j]+=ed[j][t]<64;}
  for(int i=0;i<N;i++)F[M+j][i]=A[Q[j][0]][i]-A[Q[j][1]][i];
  for(int a=0;a<64;a++)for(int t=0;t<6;t++)if(a>>t&1)spread[j][a].add(ed[j][t]);
  for(int ch=0;ch<2;ch++)for(int u=0;u<64;u++)for(int f=0;f<64;f++){
   int uu=0,ff=63;bool any=false;
   for(int x=u;;x=(x-1)&u){
    if((x&f)==f){int a=0,b=0;for(int k=0;k<3;k++){
     a|=int(spread[j][x].has(Q[j][2*k]))<<k;b|=int(spread[j][x].has(Q[j][2*k+1]))<<k;}
     if(!a||!b||(!ch&&a==b)){uu|=x;ff&=x;any=true;}
    }
    if(!x)break;
   }
   lut[j][ch][u][f]={(unsigned char)uu,(unsigned char)(any?ff:64)};
  }
 }
 for(int i=0;i<105;i++){owner[i]=3;for(int t=0;t<3;t++)for(int j:J[t])if(F[i][j]){
  if(owner[i]!=3&&owner[i]!=t)abort();owner[i]=t;}}
 for(int h=0;h<27;h++)for(int k=0;k<3;k++){
  int x=h/pw[k]%3;wt[h]+=x!=0;
  for(int t=0;t<3;t++){int j=J[t][k];if(x)on[t][h]|=1u<<j;if(x==2)two[t][h]|=1u<<j;
   for(int i=0;i<105;i++)tipadd[t][h][i]+=F[i][j]*x;}
 }
}
int hits,calls;I ar,sval;X wit[4];unsigned bwit[4],S,T;int nodes;
Z rl,bl,fl,wide,opens,trees,finals,masks;
struct Levels{B h[4];};
void binary(Levels lev,B newzero,unsigned rem,unsigned x,unsigned one,unsigned zero){
 if(hits==4||++calls>170)return;
 for(;;){
  while(newzero.any()){int i=newzero.pop();one|=rp[i]&rem;zero|=rn[i]&rem;}
  if(one&zero)return;
  unsigned todo=(one|zero)&rem;if(!todo)break;
  int j=__builtin_ctz(todo);unsigned bit=1u<<j;
  B loss=(one&bit)?neg[j]:pos[j];if(one&bit)x|=bit;
  one&=~bit;zero&=~bit;rem^=bit;
  if((loss&lev.h[0]).any())return;
  newzero=loss&lev.h[1];
  for(int k=0;k<3;k++)lev.h[k]=(lev.h[k]-loss)|(lev.h[k+1]&loss);
  lev.h[3]=lev.h[3]-loss;
 }
 if(!rem){
  for(int i=0;i<M;i++)if(sval[i]+__builtin_popcount(rp[i]&x)-__builtin_popcount(rn[i]&x)<0)abort();
  for(int j=0;j<hits;j++)if(bwit[j]==x)abort();bwit[hits++]=x;return;
 }
 unsigned b=rem&-rem;binary(lev,{},rem,x,0,b);binary(lev,{},rem,x,b,0);
}
bool cube(const I&b){
 Levels lev{};
 for(int i=0;i<M;i++){if((b[i]-ar[i])%3)abort();sval[i]=(b[i]-ar[i])/3;
  int k=sval[i]+pcount[i];if(k<0)return false;if(k<4)lev.h[k].add(i);
  // If initially >=4 it can become tight only if ALL four entries
  // are set against it. Represent exactly enough levels below instead.
 }
 // Rows starting above 3 either are tautologies in the binary cube
 // (max loss <=4), or have max 4 and can attain zero but never violate.
 hits=calls=0;binary(lev,lev.h[0],vars,0,0,0);return hits==4;
}
void dfs(const I&s,X l,X u,int lim){
 if(hits==4||++calls>lim)return;
 for(bool again=true;again;){
  again=false;
  for(int i=0;i<M;i++){
   auto&r=rw[i];int mx=s[i];for(int k=0;k<r.n;k++)mx+=r.c[k]>0?u[r.j[k]]:-l[r.j[k]];
   if(mx<0)return;
   for(int k=0;k<r.n;k++){int j=r.j[k];if(r.c[k]>0&&l[j]<u[j]-mx){l[j]=u[j]-mx;again=true;}
    if(r.c[k]<0&&u[j]>l[j]+mx){u[j]=l[j]+mx;again=true;}}
  }
 }
 int t=-1;for(int j=0;j<N;j++)if(l[j]<u[j]&&(t<0||u[j]-l[j]<u[t]-l[t]))t=j;
 if(t<0){
  for(int i=0;i<M;i++){int v=s[i];for(int j=0;j<N;j++)v+=A[i][j]*l[j];if(v<0)abort();}
  for(int j=0;j<hits;j++)if(wit[j]==l)abort();wit[hits++]=l;return;
 }
 int b=u[t];for(int v=l[t];v<=b&&hits<4&&calls<=lim;v++){l[t]=u[t]=v;dfs(s,l,u,lim);}
}
bool many(const I&b,int a,int e,int lim){
 I s;for(int i=0;i<M;i++)s[i]=(b[i]-ar[i])/3;
 X l,u;l.fill(a);u.fill(e);hits=calls=0;dfs(s,l,u,lim);return hits==4;
}
bool prove(I b,X l,X u,State s,int depth){
 if(++nodes>45000||depth>120)return false;
 for(int round=0;;round++){
  if(round>120)return false;
  for(int i=0;i<M;i++)if(!b[i]&&!s.z.has(i))b[i]=3;
  for(auto &q:path){int e=q[0],a=q[1],j=q[2];
   if(s.f.has(a))u[j]=min(u[j],-b[e]);if(s.f.has(e))l[j]=max(l[j],b[a]);
   if(l[j]>u[j]){bl++;return true;}}
  for(auto &q:path)b[q[1]]=max(b[q[1]],b[q[0]]+l[q[2]]);
  for(int i=62;i>=0;i--){auto&q=path[i];b[q[0]]=max(b[q[0]],b[q[1]]-u[q[2]]);}
  B z;for(int i=0;i<M;i++){if(b[i]>100000)return false;if(!b[i])z.add(i);}
  if(z==s.z)break;s.z=z;if(!close(s)){rl++;return true;}
 }
 if(cube(b)){fl++;return true;}
 if(many(b,-1,2,350)){wide++;return true;}
 int best=-1,bj=-1,bp=0;
 for(int j=0;j<N;j++){
  int v[3];for(int t=0;t<3;t++)v[t]=b[Q[j][2*t]]-b[Q[j][2*t+1]];
  int lo=min({v[0],v[1],v[2]}),hi=max({v[0],v[1],v[2]});if(lo==hi)continue;if((hi-lo)%3)abort();
  for(int p:{lo,hi-3,v[1],v[1]-3})if(p>=lo&&p<hi){
   int a=0,e=0,g=0,h=0;for(int t=0;t<3;t++)if(v[t]>p){a+=!b[Q[j][2*t+1]];g+=min(4,(v[t]-p)/3);}
    else{e+=!b[Q[j][2*t]];h+=min(4,(p+3-v[t])/3);}
   int c=1000*min(a,e)+100*(a+e)+10*min(g,h)+g+h;if(c>best){best=c;bj=j;bp=p;}
  }
 }
 if(bj<0){if(many(b,-3,4,16000)){wide++;return true;}
  printf("BALANCED %u %u",S,T);for(int x:b)printf(" %d",x);puts("");return false;}
 if(bp<l[bj]||bp+3>u[bj])abort();X v=u;v[bj]=bp;
 if(!prove(b,l,v,s,depth+1))return false;l[bj]=bp+3;return prove(b,l,u,s,depth+1);
}
unsigned perm(unsigned s,int g){unsigned r=0;while(s){int j=__builtin_ctz(s);s&=s-1;r|=1u<<G[g][j];}return r;}
void restrictrow(State &x,int i){if(i<M){B b;b.add(i);x.z=x.z-b;}else x.ch|=1u<<(i-M);}
int main(int argc,char**argv){
 setup();auto start=chrono::steady_clock::now();int begin=atoi(argv[1]),end=atoi(argv[2]),seconds=atoi(argv[3]),idx=0;
 for(int c=0;c<pw[12];c++){
  unsigned cs=0,ct=0;int d[12],w=0;for(int j=0;j<12;j++){d[j]=c/pw[j]%3;if(d[j]){w++;cs|=1u<<C[j];if(d[j]==2)ct|=1u<<C[j];}}
  int st=0;bool canon=true;
  for(int g=0;g<6&&canon;g++){unsigned a=perm(cs,g),b=perm(ct,g);for(unsigned t:{b,a^b}){
   if(a<cs||(a==cs&&t<ct)){canon=false;break;}if(a==cs&&t==ct)st++;}}
  if(!canon)continue;if(idx>=end)break;if(idx<begin){idx++;continue;}
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)break;
  idx++;int coef[10]={1};for(int j=0;j<9;j++)for(int k=j+1;k>0;k--)coef[k]+=2*coef[k-1];
  for(int k=0;k<=9;k++)if(w+k>=11&&w+k<=16)masks+=Z(12/st)*coef[k];
  if(w+9<11)continue;
  State root;int base[105]={};
  for(int i=0;i<105;i++){for(int j=0;j<12;j++)base[i]+=F[i][C[j]]*d[j];if(owner[i]==3&&base[i]%3)restrictrow(root,i);}
  if(!close(root))continue;
  State unary[3][27];unsigned opt[3]={};int ord[3]={0,1,2};
  for(int g=0;g<3;g++)for(int h=0;h<27;h++)if(w+wt[h]<=16&&w+wt[h]+6>=11){
   State x=root;for(int i=0;i<105;i++)if(owner[i]==g&&(base[i]+tipadd[g][h][i])%3)restrictrow(x,i);
   if(close(x)){opt[g]|=1u<<h;unary[g][h]=x;}
  }
  if(!opt[0]||!opt[1]||!opt[2])continue;
  sort(ord,ord+3,[&](int a,int b){return __builtin_popcount(opt[a])<__builtin_popcount(opt[b]);});
  int g=ord[0],h=ord[1],j=ord[2];
  for(unsigned a=opt[g];a;a&=a-1)for(unsigned b=opt[h];b;b&=b-1){
   int u=__builtin_ctz(a),v=__builtin_ctz(b),ww=w+wt[u]+wt[v];if(ww>16||ww+3<11)continue;
   State x=merge(unary[g][u],unary[h][v]);if(!close(x))continue;
   unsigned s0=cs|on[g][u]|on[h][v],t0=ct|two[g][u]|two[h][v];
   for(unsigned e=opt[j];e;e&=e-1){
    int t=__builtin_ctz(e);if(ww+wt[t]<11||ww+wt[t]>16)continue;
    auto y=merge(x,unary[j][t]);if(!close(y))continue;
    S=s0|on[j][t];T=t0|two[j][t];finals++;
    for(int f=0;f<2;f++){
     if(f)T^=S;I b0;
     for(int i=0;i<M;i++){ar[i]=__builtin_popcount(rp[i]&S)-__builtin_popcount(rn[i]&S)
       +__builtin_popcount(rp[i]&T)-__builtin_popcount(rn[i]&T);b0[i]=(ar[i]%3+3)%3;}
     nodes=0;trees++;X l,u2;l.fill(-inf);u2.fill(inf);if(!prove(b0,l,u2,y,0)){
      if(opens<4)printf("OPEN S=%u T=%u nodes=%d\n",S,T,nodes);opens++;}
    }
   }
  }
 }
 printf("RANGE %d %d oriented_masks=%lld compatible_finals=%lld signed_trees=%lld leaves(rank_or_pattern,balance,binary,wide)=%lld,%lld,%lld,%lld open=%lld\n",
  begin,idx,masks,finals,trees,rl,bl,fl,wide,opens);
}
'''
for key,val in {'A':A,'Q':Q,'G':G,'C':C,'J':J,'PATH':order}.items():
    src=src.replace('@'+key+'@',init(val))

# Use at most two workers, and only if a second CPU is available under
# the allocation. Disjoint slices, no daemons or persistent binaries.
workers=min(2,len(os.sched_getaffinity(0))) if hasattr(os,'sched_getaffinity') else 1
q=Path('/sys/fs/cgroup/cpu.max')
if q.is_file():
    quota,period=q.read_text().split()
    if quota!='max':
        workers=max(1,min(workers,int(quota)//int(period)))
with tempfile.TemporaryDirectory(prefix='hive_paths_') as wd:
    exe=str(Path(wd)/'search')
    b=subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-x','c++','-','-std=c++17',
                      '-O3','-march=native','-o',exe],input=src,text=True,capture_output=True,timeout=32)
    if b.returncode:
        print(b.stderr[-3000:])
    else:
        ranges=[(8548,44908)] if workers==1 else [(8548,26600),(26600,44908)]
        print("workers",workers,"remaining support interval 11..16",flush=True)
        ps=[subprocess.Popen([exe,str(a),str(b),'246'],stdout=subprocess.PIPE,text=True) for a,b in ranges]
        for p in ps:
            msg=p.communicate(timeout=257)[0]
            print(msg,flush=True)
            if p.returncode:
                raise RuntimeError(p.returncode)
```
