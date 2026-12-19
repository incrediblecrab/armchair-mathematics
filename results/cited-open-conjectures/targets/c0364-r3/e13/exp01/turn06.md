```python
import itertools, shutil, subprocess, tempfile
from pathlib import Path

V = [(i,j) for i in range(9) for j in range(9-i)]
I = [p for p in V if min(*p,8-sum(p))>0]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(p):
    return {(p[0]+a,p[1]+b) for a,b in D} & set(V)
E = [(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
A = [[int(p in (v,w))-int(p in nbr(v)&nbr(w)) for p in I] for v,w in E]
Q = []
for i,j in I:
    e = [E.index(tuple(sorted(((i,j),(i+a,j+b))))) for a,b in D]
    Q.append([e[z] for z in (0,3,4,1,2,5)])
G = [[I.index(tuple((i,j,8-i-j)[l] for l in p[:2])) for i,j in I]
     for p in itertools.permutations(range(3))]
def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(t) for t in x)+'}'

# Separate structural impossibility from the four-hive test. At a site,
# if the common opposite-pair difference is positive or negative, one
# entire parity of edges is strict. If zero, only complete opposite pairs
# can be tight. These three branches cover EVERY feasible tight set,
# regardless of residue, boundary, or size.
#
# A failed structural tree returns a reusable obstruction C: every vertex
# has some tight row in C, but no row of C is eligible in this mask.
# At a rank leaf C is the support of a real/mod-large-prime deformation.
# For a site split, union the child obstructions AFTER removing the rows
# that the corresponding sign forced strict. For the zero-difference
# branch, an edge may inherit a strict opposite: include that opposite in
# the parent obstruction instead. Apply the learned cuts to whole blocks
# of 64 colorings in parallel, before expanding another search tree.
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
constexpr int N=21,M=84,P=2147483647;
constexpr unsigned ALL=(1u<<N)-1;
int A[M][N]=@A,Q[N][6]=@Q,G[6][N]=@G;
struct B{
 U a=0,b=0;
 B operator|(B x)const{return {a|x.a,b|x.b};}
 B operator&(B x)const{return {a&x.a,b&x.b};}
 B operator-(B x)const{return {a&~x.a,b&~x.b};}
 bool any()const{return a||b;}
 int size()const{return __builtin_popcountll(a)+__builtin_popcountll(b);}
 bool has(int i)const{return i<64?(a>>i&1):(b>>(i-64)&1);}
 void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 int pop(){if(a){int i=__builtin_ctzll(a);a&=a-1;return i;}
          int i=__builtin_ctzll(b);b&=b-1;return 64+i;}
 bool operator==(B x)const{return a==x.a&&b==x.b;}
};
B col[N],pos[N],neg[N];unsigned rp[M],rn[M];int opp[N][M];
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
int inv(int k){
 if(k==1||k==P-1)return k;
 Z x=k,y=1;for(int e=P-2;e;e/=2,x=x*x%P)if(e&1)y=y*x%P;return y;
}
// A large prime so every rationally full 21-column matrix is full mod P:
// every 21-square determinant has absolute value at most 2^21.
bool kernel(B z,unsigned cols,B& cut){
 unsigned active=cols;
 while(active){
  int j=__builtin_ctz(active);active&=active-1;
  if(!(col[j]&z).any()){cut=col[j];return true;}
 }
 int mat[N][N]={},rk=0,need=__builtin_popcount(cols);
 B zz=z;
 while(zz.any()){
  int i=zz.pop(),x[N]={};
  unsigned u=(rp[i]|rn[i])&cols;
  if(!u)continue;
  while(u){int j=__builtin_ctz(u);u&=u-1;x[j]=rp[i]>>j&1?1:P-1;}
  for(int j=0;j<N;j++)if(x[j]){
   if(!mat[j][j]){
    int f=inv(x[j]);
    for(int k=j;k<N;k++)if(x[k])mat[j][k]=Z(x[k])*f%P;
    if(++rk==need)return false;
    break;
   }
   int f=x[j];for(int k=j;k<N;k++)if(mat[j][k]){
    x[k]-=int(Z(f)*mat[j][k]%P);if(x[k]<0)x[k]+=P;
   }
  }
 }
 B best;int bestsz=M+1;
 for(int h=0;h<N;h++)if((cols>>h&1)&&!mat[h][h]){
  int w[N]={};w[h]=1;
  for(int j=h-1;j>=0;j--)if(mat[j][j]){
   Z v=0;for(int k=j+1;k<=h;k++)if(w[k]&&mat[j][k])v=(v+Z(w[k])*mat[j][k])%P;
   w[j]=v?P-v:0;
  }
  B c;for(int i=0;i<M;i++){
   Z v=0;unsigned u=(rp[i]|rn[i])&cols;
   while(u){int j=__builtin_ctz(u);u&=u-1;v+=(rp[i]>>j&1)?w[j]:-Z(w[j]);}
   if(v%P)c.add(i);
  }
  if((c&z).any()||!c.any())abort();
  if(c.size()<bestsz){best=c;bestsz=c.size();}
 }
 if(bestsz>M)abort();cut=best;return true;
}
unsigned sup;
int nodes=0;
bool obstruction(B z,B &out){
 if(++nodes>16000)return false;
 if(kernel(z,sup,out)||(sup!=ALL&&kernel(z,ALL,out)))return true;
 int bj=-1,bscore=-1; B rem[3];
 for(int j=0;j<N;j++){
  B p=z&pos[j],m=z&neg[j];
  if(!p.any()||!m.any())continue;
  B both=p|m,unpaired;B a=both;
  while(a.any()){int e=a.pop();if(!both.has(opp[j][e]))unpaired.add(e);}
  if(!unpaired.any())continue;
  B cand[3]={p,m,unpaired};
  int score=10*min({p.size(),m.size(),unpaired.size()})+p.size()+m.size()+unpaired.size();
  // If the zero branch is contained in a sign branch it is redundant.
  if((p-unpaired).size()==0||(m-unpaired).size()==0)score+=25;
  if(score>bscore){
   bscore=score;bj=j;for(int l=0;l<3;l++)rem[l]=cand[l];
  }
 }
 if(bj<0)return false;
 B all;
 for(int l=0;l<3;l++){
  if(l==2&&(!(rem[0]-rem[2]).any()||!(rem[1]-rem[2]).any())){
   // A dominated zero branch is covered at THIS z, but the parent
   // certificate must remember why containment held.
   B p=!(rem[0]-rem[2]).any()?pos[bj]:neg[bj];
   B a=p;
   while(a.any()){
    int e=a.pop(),f=opp[bj][e];
    if(!z.has(e))all.add(e);
    else {if(z.has(f))abort();all.add(f);}
   }
   continue;
  }
  B c;
  if(!obstruction(z-rem[l],c))return false;
  if(l<2)c=c-(l==0?pos[bj]:neg[bj]);
  else{
   B x=c&rem[2];c=c-rem[2];
   while(x.any()){int e=x.pop();c.add(opp[bj][e]);}
  }
  all=all|c;
 }
 if((all&z).any()||!all.any())abort();out=all;return true;
}
unsigned perm(unsigned s,int g){
 unsigned r=0;while(s){int j=__builtin_ctz(s);s&=s-1;r|=1u<<G[g][j];}return r;
}
struct Cut{B c;vector<int> idx;};
vector<Cut> bank;
void addcut(B c){
 if(c.size()>45)return;
 Cut a;a.c=c;while(c.any())a.idx.push_back(c.pop());bank.push_back(a);
}
int main(){
 for(int i=0;i<M;i++)for(int j=0;j<N;j++)if(A[i][j]){
  (A[i][j]>0?rp[i]:rn[i])|=1u<<j;col[j].add(i);
 }
 for(int j=0;j<N;j++)for(int k=0;k<6;k++){
  int e=Q[j][k];opp[j][e]=Q[j][k^1];(k%2?neg[j]:pos[j]).add(e);
 }
 for(B c:col)addcut(c);
 for(int j=0;j<N;j++)for(int h=0;h<j;h++)if((col[j]&col[h]).any())
  for(int d:{1,-1}){B c;for(int i=0;i<M;i++)if(A[i][j]+d*A[i][h])c.add(i);addcut(c);}
 vector<Cut> basic=bank;
 for(int k:{4,5,6,7,8,19,9,18,10,17,11,16,12,15,13,14}){
  Z nsign=0,via=0,surv=0,survw=0,trees=0,spent=0;int samples=0;
  for(sup=1;sup<=ALL;sup++)if(__builtin_popcount(sup)==k){
   bool canonical=true;
   for(int g=0;g<6;g++)if(perm(sup,g)<sup){canonical=false;break;}
   if(!canonical)continue;
   if(sec()>238){
    printf("PARTIAL k=%d next_support=%u colorings=%lld structural_survivors=%lld trees=%lld bank=%zu\n",
           k,sup,nsign,surv,trees,bank.size());return 0;
   }
   int orbit=0;for(int g=0;g<6;g++)orbit+=perm(sup,g)==sup;orbit=6/orbit;
   unsigned coord[N],v=sup;for(int j=0;j<k;j++){coord[j]=v&-v;v-=coord[j];}
   // First color fixed; r and -r have precisely the same eligible rows.
   int nb=1<<(k-1),small=min(6,k-1),nlo=1<<small;
   U mask=nlo==64?~U(0):(U(1)<<nlo)-1;
   U lower[M][3]={};int base[M];
   for(int i=0;i<M;i++){
    base[i]=__builtin_popcount(sup&rp[i])-__builtin_popcount(sup&rn[i]);
    for(int b=0;b<nlo;b++){
     int val=base[i];
     for(int j=0;j<small;j++)if(b>>j&1){
      val+=int(bool(rp[i]&coord[j+1]))-int(bool(rn[i]&coord[j+1]));
     }
     lower[i][(val%3+3)%3]|=U(1)<<b;
    }
   }
   // Cut bank local to this support: local learned deformations apply
   // across all its assignments, including subsequent 64-color batches.
   bank.resize(basic.size());
   for(int b0=0;b0<nb;b0+=nlo){
    unsigned high=0;for(int j=small;j<k-1;j++)if(b0>>j&1)high|=coord[j+1];
    U e[M],live=mask;for(int i=0;i<M;i++){
     int t=__builtin_popcount(rn[i]&high)-__builtin_popcount(rp[i]&high);
     e[i]=lower[i][(t%3+3)%3];
    }
    auto hit=[&](const Cut &c){
     U u=0;for(int i:c.idx){u|=e[i];if((u&live)==live)break;}return u;
    };
    for(auto &c:bank){live&=hit(c);if(!live)break;}
    nsign+=nlo;via+=nlo-__builtin_popcountll(live);
    while(live){
     int j=__builtin_ctzll(live);U pick=U(1)<<j;B z,c;
     for(int i=0;i<M;i++)if(e[i]&pick)z.add(i);
     nodes=0;trees++;bool bad=obstruction(z,c);spent+=nodes;
     if(!bad){
      surv++;survw+=2*orbit;
      if(samples++<2){
       unsigned t=high;for(int h=0;h<small;h++)if(j>>h&1)t|=coord[h+1];
       printf("structural survivor (not yet a lift) k=%d support=%u twos=%u nodes=%d\n",k,sup,t,nodes);
      }
      live^=pick;
     }else{
      U ok=0;B d=c;while(d.any())ok|=e[d.pop()];
      if(ok&pick)abort();
      via+=__builtin_popcountll(live&~ok)-1;live&=ok;
      if(bank.size()<basic.size()+2048)addcut(c);
     }
    }
   }
  }
  printf("COMPLETE k=%d sign_quotient_colorings=%lld skipped_by_cuts=%lld trees=%lld tree_nodes=%lld structural_survivors=%lld oriented_survivor_masks=%lld elapsed=%.2f\n",
         k,nsign,via,trees,spent,surv,survw,sec());fflush(stdout);
 }
}
'''.replace('@A',init(A)).replace('@G',init(G)).replace('@Q',init(Q))
with tempfile.TemporaryDirectory(prefix='hive_struct_') as tmp:
    exe = str(Path(tmp)/'run')
    cc = shutil.which('g++') or shutil.which('clang++')
    b = subprocess.run([cc,'-x','c++','-','-std=c++17','-O3','-march=native','-o',exe],
                       input=src,text=True,capture_output=True,timeout=35)
    if b.returncode:
        print(b.stderr[:3000])
    else:
        subprocess.run([exe],check=True,timeout=253)
```
