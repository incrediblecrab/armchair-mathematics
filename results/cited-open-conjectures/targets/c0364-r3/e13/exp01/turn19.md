```python
import itertools, math, os, shutil, subprocess, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

start=time.monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
I=[v for v in V if min(*v,8-sum(v))>0]
bar=[(i-1,j-1,7-i-j) for i,j in I]
D=[(1,0),(0,1),(-1,1),(-1,0),(-1,0+0),(1,-1)]
D[4]=(0,-1)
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
out={e:(f,j) for j,q in enumerate(Q) for e,f in zip(q[1::2],q[::2])}
path=[]
for e in sorted(set(range(84))-{f for f,j in out.values()}):
    while e in out:
        f,j=out[e];path.append([e,f,j]);e=f
assert len(path)==63 and len(I)==21 and len(E)==84

# Independent orbit census, in the same increasing ternary core order.
perm=[[sum(1<<C.index(g[C[j]]) for j in range(12) if s>>j&1) for s in range(4096)] for g in G]
code=[sum(3**j for j in range(12) if s>>j&1) for s in range(4096)]
coef=[sum(math.comb(9,k)*2**k for k in range(10) if 11<=w+k<=16) for w in range(13)]
cores=[]
for s in range(4096):
    if min(g[s] for g in perm)!=s:
        continue
    stab=[g for g in perm if g[s]==s]
    t=s
    while True:
        orb=[v for g in stab for v in (g[t],s^g[t])]
        if t==min(orb):
            cores.append((code[s]+code[t],12//orb.count(t)*coef[s.bit_count()]))
        if not t:
            break
        t=(t-1)&s
cores.sort()
pref=[0]
for _,w in cores:
    pref.append(pref[-1]+w)
assert len(cores)==44908 and pref[-1]==sum(math.comb(21,k)*2**k for k in range(11,17))
old=[(0,8548,1611746944),(8548,14095,1181714560),(14095,20347,1320824192),
     (20347,25318,1035447168),(26600,32322,1103378048),(32322,35989,686946816),
     (38615,41214,454910704)]
assert all(pref[b]-pref[a]==w for a,b,w in old)
gaps=[(25318,26600),(35989,38615),(41214,44908)]
print("independent census: middle strata",pref[-1],"previously certified",sum(w for a,b,w in old),
      "remaining",[(a,b,pref[b]-pref[a]) for a,b in gaps],flush=True)

def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(t) for t in x)+'}'

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#if defined(__BMI2__)
#include <immintrin.h>
#endif
using namespace std;using U=uint64_t;using Z=long long;
constexpr int N=21,M=84,P=2147483647,inf=1000000;constexpr unsigned mask=(1u<<N)-1;
int A[M][N]=@A@,Q[N][6]=@Q@,G[6][N]=@G@,C[12]=@C@,J[3][3]=@J@,path[63][3]=@PATH@;
using I=array<int,M>;using X=array<int,N>;
struct B{U a=0,b=0;
 void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 bool has(int i)const{return i<64?(a>>i&1):(b>>(i-64)&1);}
 B operator&(B x)const{return {a&x.a,b&x.b};} B operator|(B x)const{return {a|x.a,b|x.b};}
 B operator-(B x)const{return {a&~x.a,b&~x.b};}bool any()const{return a||b;}
 bool operator==(B x)const{return a==x.a&&b==x.b;}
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
  if(rk==N&&mov==mask)break;
 }
 RR o{{},rk==N};if(o.ok)for(int j=0;j<N;j++)if(!(mov>>j&1))o.f.add(at[j]);return o;
}
RR calc(B z){
 for(B c:col)if(!(c&z).any())return {{},false};
 U p[N]={},m[N]={},mov=0;int at[N]={},rk=0;B zz=z;
 while(zz.any()){
  int i=zz.pop();U x=rp[i],y=rn[i];
  for(;;){
   U v=(x|y)&mask;if(!v){mov|=(x|y)>>N;break;}
   int j=__builtin_ctzll(v);U bit=U(1)<<j;
   if(!p[j]){x|=bit<<N;if(y&bit)swap(x,y);p[j]=x;m[j]=y;at[j]=i;rk++;break;}
   U a=p[j],b=m[j];if(x&bit)swap(a,b);if((a&x)||(b&y))return slow(z);
   U cancel=(x&b)|(y&a);x=(x|a)&~cancel;y=(y|b)&~cancel;
  }
  if(rk==N&&mov==mask)break;
 }
 RR o{{},rk==N};if(o.ok)for(int j=0;j<N;j++)if(!(mov>>j&1))o.f.add(at[j]);return o;
}
struct Cache{B z;RR r;bool valid=false;}cache[1<<17];
RR rc(B z){
 U h=z.a^(z.b*0x9e3779b97f4a7c15ull);h^=h>>31;h*=0xbf58476d1ce4e5b9ull;
 auto &c=cache[(h^(h>>32))&((1<<17)-1)];if(c.valid&&c.z==z)return c.r;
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
unsigned on[3][27],two[3][27];int wt[27],pw[13],owner[105],tipadd[3][27][105],F[105][N],pc[M],nc[M];
struct Row{int n=0,j[4],c[4];}rw[M];
void setup(){
 pw[0]=1;for(int j=0;j<12;j++)pw[j+1]=3*pw[j];
 for(int i=0;i<M;i++)for(int j=0;j<N;j++)if((F[i][j]=A[i][j])){
  (A[i][j]>0?rp[i]:rn[i])|=1u<<j;(A[i][j]>0?pos[j]:neg[j]).add(i);col[j].add(i);
  (A[i][j]>0?pc[i]:nc[i])++;auto&r=rw[i];int t=r.n++;r.j[t]=j;r.c[t]=A[i][j];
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
int hits,calls,lim,width;I ar,sval;unsigned S,T;int nodes;
Z rl,bl,fl,wide,opens,trees,finals,masks;
using Small=array<signed char,N>;Small wit[4];
struct Box{Small l,u;array<unsigned char,M> mx;};
bool drop(Box&d,B loss,int amt,B &dirty){
 if(!amt)return true;
 while(loss.any()){int i=loss.pop(),v=int(d.mx[i])-amt;if(v<0)return false;d.mx[i]=v;if(v<width)dirty.add(i);}
 return true;
}
void dfs(Box d,B dirty){
 if(hits==4||++calls>lim)return;
 while(dirty.any()){
  int i=dirty.pop(),a=d.mx[i];auto&r=rw[i];
  for(int h=0;h<r.n;h++){int j=r.j[h],dl=d.u[j]-d.l[j]-a;if(dl<=0)continue;
   if(r.c[h]>0){d.l[j]+=dl;if(!drop(d,neg[j],dl,dirty))return;}
   else{d.u[j]-=dl;if(!drop(d,pos[j],dl,dirty))return;}
  }
 }
 int best=99,t=-1;for(int j=0;j<N;j++){int w=d.u[j]-d.l[j];if(w&&w<best){best=w;t=j;if(w==1)break;}}
 if(t<0){
  for(int i=0;i<M;i++){int v=sval[i];auto&r=rw[i];for(int h=0;h<r.n;h++)v+=r.c[h]*d.l[r.j[h]];if(v<0)abort();}
  for(int j=0;j<hits;j++)if(wit[j]==d.l)abort();wit[hits++]=d.l;return;
 }
 for(int v=d.l[t];v<=d.u[t]&&hits<4&&calls<=lim;v++){
  Box child=d;B q;child.l[t]=child.u[t]=v;
  if(drop(child,pos[t],d.u[t]-v,q)&&drop(child,neg[t],v-d.l[t],q))dfs(child,q);
 }
}
bool four(int a,int e,int budget){
 Box d;d.l.fill(a);d.u.fill(e);B q;width=e-a;
 for(int i=0;i<M;i++){int v=sval[i]+e*pc[i]-a*nc[i];if(v<0)return false;
  d.mx[i]=min(v,200);if(v<width)q.add(i);}
 hits=calls=0;lim=budget;dfs(d,q);return hits==4;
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
 for(int i=0;i<M;i++){if((b[i]-ar[i])%3)abort();sval[i]=(b[i]-ar[i])/3;}
 if(four(0,1,100)){fl++;return true;}
 if(four(-1,2,350)){wide++;return true;}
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
 if(bj<0){if(four(-3,4,16000)){wide++;return true;}
  printf("BALANCED %u %u",S,T);for(int x:b)printf(" %d",x);puts("");return false;}
 if(bp<l[bj]||bp+3>u[bj])abort();X v=u;v[bj]=bp;
 if(!prove(b,l,v,s,depth+1))return false;l[bj]=bp+3;return prove(b,l,u,s,depth+1);
}
unsigned perm(unsigned s,int g){unsigned r=0;while(s){int j=__builtin_ctz(s);s&=s-1;r|=1u<<G[g][j];}return r;}
void restrictrow(State &x,int i){if(i<M){B b;b.add(i);x.z=x.z-b;}else x.ch|=1u<<(i-M);}
State pairinfo[3][27][27];unsigned okpair[3][27];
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
  for(int k=0;k<3;k++){
   int p=k==2?h:g,q=k==0?h:j;
   for(unsigned a=opt[p];a;a&=a-1){
    int u=__builtin_ctz(a);unsigned ok=0;
    for(unsigned b=opt[q];b;b&=b-1){int v=__builtin_ctz(b),ww=w+wt[u]+wt[v];if(ww>16||ww+3<11)continue;
     auto y=merge(unary[p][u],unary[q][v]);if(close(y)){pairinfo[k][u][v]=y;ok|=1u<<v;}}
    okpair[k][u]=ok;
   }
  }
  for(unsigned a=opt[g];a;a&=a-1){
   int u=__builtin_ctz(a);
   for(unsigned b=okpair[0][u];b;b&=b-1){
    int v=__builtin_ctz(b),ww=w+wt[u]+wt[v];
    unsigned s0=cs|on[g][u]|on[h][v],t0=ct|two[g][u]|two[h][v];
    for(unsigned e=okpair[1][u]&okpair[2][v];e;e&=e-1){
     int t=__builtin_ctz(e);if(ww+wt[t]<11||ww+wt[t]>16)continue;
     auto y=merge(pairinfo[0][u][v],merge(pairinfo[1][u][t],pairinfo[2][v][t]));if(!close(y))continue;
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
 }
 printf("R %d %d %lld %lld %lld %lld %lld %lld %lld %lld\n",begin,idx,masks,finals,trees,rl,bl,fl,wide,opens);
}
'''
for key,val in {'A':A,'Q':Q,'G':G,'C':C,'J':J,'PATH':path}.items():
    src=src.replace('@'+key+'@',init(val))

# Explicit control: list the five base tableaux in a compact form (each
# string reads one skew row from left to right). Independently recheck
# the exact denominator and determinant of its vertex.
import sympy as sp
from itertools import accumulate
lam=(3,2,2,1,0,0,0,0)
mu=lam
nu=(4,4,3,2,2,1,0,0)
H0=[21,31,39,45,48,48,27,35,43,48,48,31,39,45,48,33,39,45,33,39,33]
H=dict(zip(I,H0))
for k in range(9):
    H[k,0]=3*sum(lam[:k])
    H[8-k,k]=3*(sum(lam)+sum(mu[:k]))
    H[0,k]=3*sum(nu[:k])
sl=[H[v]+H[w]-sum(H[p] for p in nb(v)&nb(w)) for v,w in E]
sel=[0,6,9,11,12,16,20,22,24,27,34,37,43,55,56,57,63,66,69,73,76]
assert min(sl)>=0 and all(sl[i]==0 for i in sel) and any(x%3 for x in H0)
det=sp.Matrix([A[i] for i in sel]).det()
cells=[(i,j) for i in range(8) for j in reversed(range(lam[i],nu[i]))]
tabs=[]
def tableau(z,f,u):
    if z==len(cells):
        tabs.append(tuple(''.join(str(f[i,j]+1) for j in range(lam[i],nu[i])) for i in range(6)))
        return
    i,j=cells[z]
    for k in range(4):
        if u[k]>=mu[k] or (k and u[k]>=u[k-1]) or k>f.get((i,j+1),8) or k<=f.get((i-1,j),-1):
            continue
        f[i,j]=k;u[k]+=1
        tableau(z+1,f,u)
        u[k]-=1;del f[i,j]
tableau(0,{},[0]*4)
assert det==3 and len(tabs)==5
print("minimum-size control, determinant",det,"exhaustive base tableaux",tabs,flush=True)
base_counts=[4,14,50,120,322,692,1581,3200,6276,12044,22109,39612,68723,116857,193553,316440,504799,796820]
print("independent size census through N=27: total base-three fibers",sum(base_counts),flush=True)

workers=min(8,len(os.sched_getaffinity(0))) if hasattr(os,'sched_getaffinity') else 1
q=Path('/sys/fs/cgroup/cpu.max')
if q.is_file():
    quota,period=q.read_text().split()
    if quota!='max':
        workers=max(1,min(workers,int(quota)//int(period)))
with tempfile.TemporaryDirectory(prefix='hive_finish_') as wd:
    exe=str(Path(wd)/'search')
    b=subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-x','c++','-','-std=c++17',
                      '-O3','-march=native','-o',exe],input=src,text=True,capture_output=True,timeout=32)
    if b.returncode:
        print(b.stderr[-3000:])
    else:
        deadline=start+280
        jobs=sorted(((i,min(i+120,b)) for a,b in gaps for i in range(a,b,120)),reverse=True)
        def run(job):
            a,b=job
            budget=int(deadline-time.monotonic())
            if budget<=0:
                return None
            p=subprocess.run([exe,str(a),str(b),str(budget)],capture_output=True,text=True,timeout=budget+8,check=True)
            lines=p.stdout.splitlines()
            for s in lines[:-1]:
                print(s,flush=True)
            tag,*nums=lines[-1].split()
            x,y,*v=map(int,nums)
            assert tag=='R' and x==a and a<=y<=b and v[0]==pref[y]-pref[x] and v[2]==2*v[1]
            return x,y,v
        print("allocated workers used",workers,"remaining jobs",len(jobs),flush=True)
        with ThreadPoolExecutor(max_workers=workers) as pool:
            records=sorted(r for r in pool.map(run,jobs) if r is not None)
        covered=bytearray(len(cores))
        for a,b,w in old:
            covered[a:b]=bytes([1])*(b-a)
        tot=[0]*8
        for a,b,v in records:
            assert not any(covered[a:b])
            if not v[-1]:
                covered[a:b]=bytes([1])*(b-a)
            tot=[x+y for x,y in zip(tot,v)]
        rest=[(i,i+len(list(g))) for val,g0 in itertools.groupby(enumerate(covered),lambda p:p[1])
              if not val for g in [iter(g0)] for i,_ in [next(g)]]
        # Give half-open intervals even for singleton residuals.
        rest=[(a,b+1) for a,b in rest]
        print("new totals (mask_weight,finals,signed_trees,rank_or_pattern,balance,cube,wide,open)",tot)
        print("remaining half-open core intervals",rest,"uncovered oriented masks",
              sum(pref[b]-pref[a] for a,b in rest))
        if not rest:
            print("ALL SUPPORTS CLOSED. Middle coverage",pref[-1],"other nonzero masks",3**21-1-pref[-1],
                  "combined",3**21-1)
```
