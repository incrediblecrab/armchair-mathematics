```python
import tempfile, subprocess, time
from pathlib import Path

# Fixed-core sign cut. Put H=W^(-1/2) S_+ W^(-1/2), R=2H-A.
# RWR=AWA exactly, because (2S_+-S)^2=S^2. At a stationary
# crossing H_ii >= p/rho > 2/3. If ij is an addable nonedge, the
# legal change N(i) -> N(i) union {j} implies H_ij <= 0.
# For v=r e_i-s e_j, the i,j coordinates alone therefore give
#   9 sum_k w_k (r A_ik-s A_jk)^2 > 16(r^2 w_i+s^2 w_j).
# This distinguishes fixed nonmaximal cores from their completions.
# Apply it to the full census, with independent-set stationarity cuts.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using Z=boost::multiprecision::cpp_int;
using U=uint64_t;using R=array<int,10>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
R decode(U c,int n){
 R a{};for(int j=1,k=0;j<n;j++)for(int i=0;i<j;i++,k++)if(c>>k&1)
 {a[i]|=1<<j;a[j]|=1<<i;}return a;
}
void refine(const R&a,R&p,int&k){
 for(int s=0;s<k;s++)for(int t=0;t<k;t++){
  int cell=p[t];if(!(cell&(cell-1)))continue;
  int b[11]={},l=0;
  for(int z=cell;z;z&=z-1)b[pc(a[lo(z)]&p[s])]|=z&-z;
  for(int z:b)l+=(z!=0);if(l==1)continue;
  for(int j=k-1;j>t;j--)p[j+l-1]=p[j];
  int h=t;for(int z:b)if(z)p[h++]=z;
  k+=l-1;refine(a,p,k);return;
 }
}
U canon(const R&a,R p,int k,int n){
 if(k==n){U c=0;for(int j=1,h=0;j<n;j++)for(int i=0;i<j;i++,h++)
  if(a[lo(p[j])]&p[i])c|=U(1)<<h;return c;}
 int t=-1;for(int j=0;j<k;j++)if(pc(p[j])>1&&(t<0||pc(p[j])<pc(p[t])))t=j;
 int seen=0;U best=~U(0);
 for(int z=p[t];z;z&=z-1){
  int i=lo(z),bit=1<<i;bool twin=false;
  for(int v=seen;v;v&=v-1){int j=lo(v);
   if(((a[i]^a[j])&~(bit|(1<<j)))==0){twin=true;break;}}
  if(twin)continue;seen|=bit;R q=p;
  for(int j=k-1;j>t;j--)q[j+1]=q[j];
  q[t]=bit;q[t+1]=p[t]^bit;int h=k+1;refine(a,q,h);
  best=min(best,canon(a,q,h,n));
 }return best;
}
bool conn(const R&a,bool comp){
 int seen=1,todo=1;while(todo){int i=lo(todo);todo&=todo-1;
 int x=(comp?~a[i]:a[i])&1023&~seen;todo|=x;seen|=x;}return seen==1023;
}
bool color(const R&a,int left,int x=0,int y=0,int z=0){
 if(!left)return true;int i=-1,best=-1;
 for(int t=left;t;t&=t-1){int j=lo(t),b=a[j];
 int s=16*((bool)(b&x)+(bool)(b&y)+(bool)(b&z))+pc(b&left);
 if(s>best){i=j;best=s;}}
 int b=a[i],bit=1<<i,L=left^bit;
 return (!(b&x)&&color(a,L,x|bit,y,z))||(x&&!(b&y)&&color(a,L,x,y|bit,z))||
        (y&&!(b&z)&&color(a,L,x,y,z|bit));
}
vector<U> census(){
 vector<U> prev{0};
 for(int n=2;n<=10;n++){
  unordered_set<U> next;next.reserve(prev.size()*(n<9?6:15));int high=1<<(n-1);
  for(U c:prev){
   R a=decode(c,n-1);bool ind[512],tf[512];ind[0]=tf[0]=true;
   int deg[10];for(int i=0;i<n-1;i++)deg[i]=pc(a[i]);
   for(int x=0;x<high;x++){
    if(x){int i=lo(x),t=x&(x-1);ind[x]=ind[t]&&!(a[i]&t);tf[x]=tf[t]&&ind[a[i]&t];}
    if(!tf[x])continue;int d=pc(x);bool ok=true;
    for(int i=0;i<n-1;i++)if(d>deg[i]+((x>>i)&1)){ok=false;break;}if(!ok)continue;
    R b=a;b[n-1]=x;for(int z=x;z;z&=z-1)b[lo(z)]|=high;
    R p{};int k=1;p[0]=2*high-1;refine(b,p,k);
    if(p[0]&high)next.insert(canon(b,p,k,n));
   }
  }prev.assign(next.begin(),next.end());
 }
 assert(prev.size()==2894632);vector<U> result;
 for(U c:prev){R a=decode(c,10);bool twin=false,add=false;
  for(int i=0;i<10;i++)for(int j=0;j<i;j++){
   twin|=(a[i]==a[j]);if(add||(a[i]>>j&1))continue;
   int v=a[i]&a[j];bool blk=false;for(int t=v;t;t&=t-1)blk|=(bool)(v&a[lo(t)]);
   add|=!blk;
  }
  if(add&&!twin&&conn(a,false)&&conn(a,true)&&!color(a,1023))result.push_back(c);
 }
 sort(result.begin(),result.end());assert(result.size()==659633);return result;
}
struct Row{R h;int typ,i,j,r,s;};
Z det(vector<vector<Z>> a){
 int n=a.size();if(!n)return 1;Z den=1,sg=1;
 for(int k=0;k<n-1;k++){
  int p=k;while(p<n&&a[p][k]==0)p++;if(p==n)return 0;
  if(p!=k){swap(a[p],a[k]);sg=-sg;}
  for(int i=k+1;i<n;i++)for(int j=k+1;j<n;j++)
   a[i][j]=(a[i][j]*a[k][k]-a[i][k]*a[k][j])/den;
  den=a[k][k];
 }return sg*a[n-1][n-1];
}
struct Proof{vector<int> ix;vector<Z> y;};
bool check(const vector<Row>&rs,Proof&f){
 if(f.y.empty())return false;
 bool pos=false;for(auto&v:f.y){if(v<0)return false;pos|=v>0;}if(!pos)return false;
 for(int k=0;k<10;k++){Z s=0;for(int j=0;j<(int)f.y.size();j++)s+=f.y[j]*rs[f.ix[j]].h[k];if(s>0)return false;}
 return true;
}
// Search the conic alternative: for strict rows H w > 0, find y>=0,
// nonzero, H' y<=0. The tableau is only for discovering support.
// Check every emitted certificate in integers, even at zero margin.
bool exclude(const vector<Row>&rs,Proof&f){
 int m=rs.size(),C=1;
 for(auto&r:rs)for(int v:r.h)C=max(C,1-v);
 vector<double> dat(11*(m+1));auto row=[&](int i){return dat.data()+i*(m+1);};
 int bas[10];vector<int>var(m);iota(var.begin(),var.end(),0);
 for(int i=0;i<10;i++){bas[i]=m+i;row(i)[m]=1;for(int j=0;j<m;j++)row(i)[j]=C+rs[j].h[i];}
 fill(row(10),row(10)+m,-1.);
 for(int it=0;it<130;it++){
  double*obj=row(10);
  if(C*obj[m]>1+1e-8)break;
  int s=-1;for(int j=0;j<m;j++)if(obj[j]<-1e-9&&(s<0||obj[j]<obj[s]-1e-11))s=j;
  if(s<0)break;
  int r=-1;for(int i=0;i<10;i++)if(row(i)[s]>1e-10){
   if(r==-1){r=i;continue;}
   double v=row(i)[m]*row(r)[s]-row(r)[m]*row(i)[s];
   if(v< -1e-12||(abs(v)<1e-12&&bas[i]<bas[r]))r=i;
  }
  if(r<0)return false;double*rr=row(r);double piv=rr[s];
  for(int j=0;j<=m;j++)if(j!=s)rr[j]/=piv;rr[s]=1/piv;
  for(int i=0;i<11;i++)if(i!=r){double*ri=row(i);double e=ri[s];
   if(abs(e)>1e-16){for(int j=0;j<=m;j++)if(j!=s)ri[j]-=e*rr[j];}
   ri[s]=-e/piv;
  }swap(var[s],bas[r]);
 }
 if(C*row(10)[m]<1-1e-8)return false;
 f={};vector<int> tight(10,1);
 for(int i=0;i<10;i++)if(bas[i]<m){
  f.ix.push_back(bas[i]);f.y.push_back(llround(row(i)[m]*1e13));
 }else tight[bas[i]-m]=0;
 if(check(rs,f))return true;
 int t=f.ix.size();if(!t)return false;vector<int> ix;
 for(int i=0;i<10;i++)if(tight[i])ix.push_back(i);assert((int)ix.size()==t);
 vector<vector<Z>> a(t,vector<Z>(t));
 for(int i=0;i<t;i++)for(int j=0;j<t;j++)a[i][j]=C+rs[f.ix[j]].h[ix[i]];
 Z den=det(a);if(!den)return false;
 for(int j=0;j<t;j++){auto b=a;for(int i=0;i<t;i++)b[i][j]=1;
  f.y[j]=det(b);if(den<0)f.y[j]=-f.y[j];}
 return check(rs,f);
}
void emit(U g,const vector<Row>&rs,const Proof&p){
 cout<<"example "<<g<<" [(type,i,j,r,s,multiplier)]:";
 for(int l=0;l<(int)p.ix.size();l++)if(p.y[l]!=0){auto&v=rs[p.ix[l]];
 cout<<" ("<<v.typ<<","<<v.i<<","<<v.j<<","<<v.r<<","<<v.s<<","<<p.y[l]<<")";}cout<<endl;
}
int main(){
 auto start=chrono::steady_clock::now();auto all=census();
 cout<<"census reproduced: "<<all.size()<<endl;
 int count[4]={},hist[46]={};vector<U> survivors;
 U digest=1469598103934665603ULL;
 for(size_t num=0;num<all.size();num++){
  U g=all[num];R a=decode(g,10);vector<Row> rs;Proof p;
  for(int i=0;i<10;i++){
   R h;for(int k=0;k<10;k++)h[k]=9*(a[i]>>k&1)-4*(1+(i==k));rs.push_back({h,0,i,0,0,0});
  }
  int level=0;
  if(!exclude(rs,p)){
   level=1;
   // For independent I of mass s: the squared-row Gram X of turn 12
   // gives p s <= (1-s) sum_{i in I} w_i d_i. Set d_U=w(N(I)).
   // Thus s<1/3 and 9 d_U > 4/(1-s). Use tangents at 0 and 1/4.
   bool ind[1024];int nb[1024];ind[0]=true;nb[0]=0;
   for(int t=1;t<1024;t++){
    int i=lo(t),b=t&(t-1);ind[t]=ind[b]&&!(a[i]&b);if(!ind[t])continue;
    nb[t]=nb[b]|a[i];R h;
    if((t|nb[t])==1023){
     for(int k=0;k<10;k++)h[k]=1-3*(t>>k&1);rs.push_back({h,1,t,0,0,0});
    }
    for(int q: {0,1}){
     for(int k=0;k<10;k++)h[k]=q?81*(nb[t]>>k&1)-32-64*(t>>k&1):
                                     9*(nb[t]>>k&1)-4-4*(t>>k&1);
     rs.push_back({h,2,t,0,q,0});
    }
   }
   if(!exclude(rs,p)){
    level=2;R ad{};
    for(int i=0;i<10;i++)for(int j=0;j<i;j++)if(!(a[i]>>j&1)){
     int v=a[i]&a[j];bool blk=false;for(int t=v;t;t&=t-1)blk|=(bool)(v&a[lo(t)]);
     if(blk)continue;ad[i]|=1<<j;ad[j]|=1<<i;
     for(auto [r,s]: {pair<int,int>{1,1},{1,2},{2,1},{1,3},{3,1}}){
      R h;for(int k=0;k<10;k++){int b=r*(a[i]>>k&1)-s*(a[j]>>k&1);
       h[k]=9*b*b-16*(r*r*(k==i)+s*s*(k==j));}
      rs.push_back({h,3,i,j,r,s});
     }
    }
    for(int i=0;i<10;i++)for(int t=ad[i];t;t&=t-1)
     for(int u=t&(t-1);u;u&=u-1){int j=lo(t),l=lo(u);
      for(int r:{1,2}){R h;for(int k=0;k<10;k++){
       int z=r*(a[i]>>k&1)-(a[j]>>k&1)-(a[l]>>k&1);
       h[k]=9*z*z-16*r*r*(k==i);}
       rs.push_back({h,4,i,j,r,l});}
     }
    if(!exclude(rs,p)){level=3;survivors.push_back(g);hist[__builtin_popcountll(g)]++;}
   }
  }
  if(!count[level]&&level<3)emit(g,rs,p);count[level]++;
  digest^=g^(U(level)<<51);digest*=1099511628211ULL;
  if((num+1)%50000==0)cout<<"processed "<<num+1<<" levels "<<count[0]<<" "<<count[1]<<" "<<count[2]<<" "<<count[3]<<endl;
  if(num%1024==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>251)break;
 }
 cout<<"final counts: original degree, independent, addable sign, open: ";
 for(int x:count)cout<<x<<" ";cout<<"ordered ID/category digest "<<hex<<digest<<dec<<"\nopen edge histogram ";
 for(int i=0;i<46;i++)if(hist[i])cout<<i<<":"<<hist[i]<<" ";
 cout<<"\nopen ID quantiles ";if(!survivors.empty())for(int k=0;k<=20;k++)
 cout<<survivors[(survivors.size()-1)*k/20]<<" ";cout<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"fixed.cpp"
    p.write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",str(p.with_suffix(""))],check=True)
    subprocess.run([str(p.with_suffix(""))],check=True,timeout=269)
```
