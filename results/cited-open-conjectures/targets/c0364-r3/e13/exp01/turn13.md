```python
import shutil, subprocess, tempfile
from pathlib import Path

V = [(i,j) for i in range(9) for j in range(9-i)]
I = [V.index((i,j)) for i,j in V if i*j and i+j<8]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def nbr(v):
    return {(v[0]+a,v[1]+b) for a,b in D} & set(V)
E = [(v,w) for v in V for w in sorted(nbr(v)) if v<w and len(nbr(v)&nbr(w))==2]
R = [[V.index(v),V.index(w),*[V.index(p) for p in sorted(nbr(v)&nbr(w))]] for v,w in E]
def init(x):
    return '{'+','.join(init(t) if isinstance(t,list) else str(t) for t in x)+'}'

# Correct the C++ name collision in turn 12. Rank is tested only for
# points not already excluded as barycenters. All tableau counts and
# membership tests use integers; hashes are never used as equality.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Z=long long;using U=uint64_t;using T=array<unsigned char,36>;
constexpr int P=2147483647;
int R[84][4]=@R@,I[21]=@I@,A[84][21],pi[45],pj[45];
int N,n,lam[8],nu[8],mu[8],used[8],w[8],off[8],sc,currentC;
T tab; map<U,vector<T>> fibers; set<T> sums;
Z shapes,base3,base4,big,pts,outsiders,vertices,vfib[3],genuine,verified;
bool hit,found3=false,timeout=false;int smallest=1000000,shown8=0,minN=1000000;
using Clock=chrono::steady_clock;auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
int ix(int i,int j){return i*(i+1)/2+j;}
int inv(int k){
 if(k==1||k==P-1)return k;
 Z x=k,y=1;for(int e=P-2;e;e/=2,x=x*x%P)if(e&1)y=y*x%P;return y;
}
int tight_rank(const vector<int>& tight,vector<int>&sel){
 int b[21][21]={};
 for(int i:tight){
  int x[21];for(int j=0;j<21;j++)x[j]=A[i][j]<0?P-1:A[i][j];
  for(int j=0;j<21;j++)if(x[j]){
   if(!b[j][j]){
    int f=inv(x[j]);for(int h=j;h<21;h++)b[j][h]=Z(f)*x[h]%P;
    sel.push_back(i);if(sel.size()==21)return 21;break;
   }
   int f=x[j];for(int h=j;h<21;h++)if(b[j][h]){
    x[h]-=int(Z(f)*b[j][h]%P);if(x[h]<0)x[h]+=P;
   }
  }
 }
 return int(sel.size());
}
void leaf(){
 if(sc==1){
  U key=0;for(int k=0;k<n;k++)key|=U(used[k])<<(6*k);
  auto &v=fibers[key];if(N<=16||v.size()<5)v.push_back(tab);
  return;
 }
 for(int j=0;j<n;j++)if(used[j]!=3*mu[j])abort();
 pts++;
 if(sums.count(tab))return;
 outsiders++;
 bool fractional=false;for(int v:tab)fractional|=v%3!=0;
 if(!fractional)abort();
 int H[45];
 for(int q=0;q<45;q++){
  int z=0;
  for(int i=0;i<min(n,pi[q]+pj[q]);i++){
   z+=3*lam[i];for(int k=0;k<min(i+1,pj[q]);k++)z+=tab[ix(i,k)];
  }
  H[q]=z;
 }
 vector<int> tight,sel;
 for(int i=0;i<84;i++){
  auto &r=R[i];int z=H[r[0]]+H[r[1]]-H[r[2]]-H[r[3]];
  if(z<0)abort();if(!z)tight.push_back(i);
 }
 if(tight_rank(tight,sel)!=21)return;
 vertices++;if(!hit){vfib[min(2,currentC-3)]++;hit=true;}
 if(currentC<smallest||N<minN||(n==8&&!shown8)||currentC==3){
  printf("VERTEX N=%d n=%d exhaustive_base=%d lambda=",N,n,currentC);
  for(int i=0;i<n;i++)printf("%d,",lam[i]);printf(" mu=");
  for(int i=0;i<n;i++)printf("%d,",mu[i]);printf(" nu=");
  for(int i=0;i<n;i++)printf("%d,",nu[i]);printf(" H=");
  for(int i:I)printf("%d,",H[i]);printf(" independent_tight=");
  for(int i:sel)printf("%d,",i);puts("");fflush(stdout);
  smallest=min(smallest,currentC);minN=min(minN,N);if(n==8)shown8=1;
 }
 if(currentC==3){
  found3=true;
  puts("THREE-HIVE SURVIVOR; not yet a stretching-law counterexample. Base tableaux:");
  U key=0;for(int k=0;k<n;k++)key|=U(mu[k])<<(6*k);
  for(auto &t:fibers.at(key)){for(int i=0;i<n*(n+1)/2;i++)printf("%d,",int(t[i]));puts("");}
 }
}
void row(int);
void fillrow(int i,int k,int left,const array<int,8>&cap,const array<int,8>&pref,const array<int,8>&col){
 if(left>col[k]||left>pref[k])return;
 int low=k?max({0,left-pref[k-1],left-col[k-1]}):left;
 for(int v=low;v<=min(cap[k],left);v++){
  tab[ix(i,k)]=v;
  if(k)fillrow(i,k-1,left-v,cap,pref,col);
  else{
   for(int j=0;j<=i;j++)used[j]+=tab[ix(i,j)];
   row(i+1);
   for(int j=0;j<=i;j++)used[j]-=tab[ix(i,j)];
  }
 }
}
void row(int i){
 if(i==n){leaf();return;}
 array<int,8>cap{},pref{},col{};
 int width=sc*w[i],pc=0,cc=sc*off[i];
 if(sc==3){
  // Letters >= i+1 can appear only in the remaining rows. Apply the
  // same suffix-capacity bound for every still higher letter.
  int cells=0,letters=0;
  for(int k=n-1;k>=i;k--){
   cells+=3*w[k];letters+=3*mu[k]-used[k];
   if(letters>cells)return;
  }
 }
 for(int k=0;k<=i;k++){
  int m=k?used[k-1]-used[k]:width;
  if(sc==3)m=min(m,3*mu[k]-used[k]);
  cap[k]=m;pc+=m;pref[k]=pc;col[k]=cc;
  if(i&&k<i)cc+=tab[ix(i-1,k)];
 }
 fillrow(i,i,width,cap,pref,col);
}
void shape(){
 if(((++shapes)&63)==0&&sec()>240){timeout=true;return;}
 fibers.clear();tab.fill(0);sc=1;
 for(int i=0;i<n;i++){w[i]=nu[i]-lam[i];off[i]=i?lam[i-1]-lam[i]:w[i];}
 row(0);sc=3;
 for(auto &kv:fibers){
  auto &v=kv.second;currentC=v.size();
  if(currentC==3)base3++;else if(currentC==4)base4++;else if(currentC>=5)big++;
  if(currentC<3||(currentC>4&&N>16))continue;
  for(int k=0;k<n;k++)mu[k]=(kv.first>>(6*k))&63;
  sums.clear();
  for(size_t i=0;i<v.size();i++)for(size_t j=0;j<=i;j++)for(size_t k=0;k<=j;k++){
   T t;for(int h=0;h<36;h++)t[h]=v[i][h]+v[j][h]+v[k][h];sums.insert(t);
  }
  hit=false;Z before=pts;
  row(0);
  if(pts-before<(Z)sums.size())abort();
  verified++;if(n==8&&hit)genuine++;
  if(found3)return;
 }
}
void inn(int i){
 if(found3||timeout)return;
 if(i<0){shape();return;}
 for(lam[i]=lam[i+1];lam[i]<=min(nu[i]-1,nu[i+1]);lam[i]++)inn(i-1);
}
void outer(int i,int top,int left){
 if(found3||timeout)return;
 if(!left){n=i;lam[n-1]=0;inn(n-2);return;}
 if(i==8)return;
 for(int a=min(top,left);a>=(left+7-i)/(8-i);a--){nu[i]=a;outer(i+1,a,left-a);}
}
int main(){
 int h=0;for(int i=0;i<9;i++)for(int j=0;i+j<=8;j++){pi[h]=i;pj[h++]=j;}
 for(int i=0;i<84;i++)for(int j=0;j<21;j++)for(int k=0;k<4;k++)
  if(R[i][k]==I[j])A[i][j]+=k<2?1:-1;
 for(N=1;N<=34;N++){
  shapes=base3=base4=big=pts=outsiders=vertices=genuine=verified=0;fill(vfib,vfib+3,0);
  double t=sec();outer(0,N,N);
  printf("%s N=%d shapes=%lld C3base=%lld C4base=%lld C5plus=%lld verified_fibers=%lld stretched_points=%lld nonsums=%lld third_vertices=%lld vertex_fibers_by_C(3,4,5plus)=%lld,%lld,%lld eight_nonempty_vertex_fibers=%lld sec=%.2f\n",
         found3||timeout?"PARTIAL":"COMPLETE",N,shapes,base3,base4,big,verified,pts,outsiders,vertices,
         vfib[0],vfib[1],vfib[2],genuine,sec()-t);fflush(stdout);
  if(found3||timeout)break;
 }
}
'''.replace('@R@',init(R)).replace('@I@',init(I))
with tempfile.TemporaryDirectory(prefix='hive_third_size_') as wd:
    exe=str(Path(wd)/'search')
    b=subprocess.run([shutil.which('g++') or shutil.which('clang++'),'-x','c++','-','-std=c++17',
                      '-O3','-march=native','-o',exe],input=src,text=True,capture_output=True,timeout=32)
    if b.returncode:
        print(b.stderr[-3000:])
    else:
        try:
            subprocess.run([exe],check=True,timeout=253)
        except subprocess.TimeoutExpired:
            print("Time limit; only COMPLETE sizes certify exhaustive strata.")
```
