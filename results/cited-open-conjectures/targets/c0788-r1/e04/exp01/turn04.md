```python
import itertools as it, subprocess, tempfile, shutil
from pathlib import Path
from collections import defaultdict

# For each oriented horizontal row histogram, compute the exact projected
# sums and a guaranteed horizontal width at each projected sum. Histograms
# are identified only by vertical translation, never by independent scaling.
def rowdata(h):
    m=sum(h)
    d={(0,0):0}
    for y,k in enumerate(h):
        e={}
        for (j,b),w in d.items():
            for u in range(k+1):
                t=(j+u,(b+y*u)%5)
                e[t]=max(e.get(t,-1),min(4,w+u*(k-u)))
        d=e
    ans=[]
    for j in range(m+1):
        a=[d.get((j,b),-1) for b in range(5)]
        mask=sum(1<<b for b,v in enumerate(a) if v>=0)
        # A complete row of five has horizontal sum zero, regardless of placement.
        zero=(j==0 or (j==5 and 5 in h))
        ans.append((mask,min(v for v in a if v>=0),max(a),int(zero)))
    return ans
data=[]
for m in range(1,9):
    for h in it.product(range(6),repeat=5):
        if sum(h)==m and h==min(h[i:]+h[:i] for i in range(5)):
            data.append(" ".join(map(str,[m,*h,*it.chain.from_iterable(rowdata(h))])))
src=r'''
#include <array>
#include <vector>
#include <algorithm>
#include <map>
#include <set>
#include <numeric>
#include <iostream>
#include <chrono>
#include <cstdlib>
using namespace std;
constexpr int K=6;
using V=array<int,K>;
struct D{int y,lo,hi,z;};
struct R{array<int,5>h;D d[9]{};};
vector<R> rows[9];
int sz[9][9]={{},{1,1},{1,2,1},{1,3,3,1},{1,4,5,4,1},{1,5,5,5,5,1},
 {1,6,10,10,10,6,1},{1,7,11,15,15,11,7,1},{1,8,13,16,17,16,13,8,1}};
int pr[9][9]={{},{1,1},{1,1,1},{1,1,1,1},{1,1,1,1,1},{1,1,1,1,1,1},
 {1,2,2,2,2,2,1},{1,2,3,3,3,3,2,1},{1,2,3,4,4,4,3,2,1}};
int pc[32],addm[32][32],image[432][512],inv[5]={0,1,3,2,4};
V ms,pos,sel,anchor; struct Pat{V j;int big,form,lam;};
vector<Pat> P; int budgetCost[9][9][4], orderK[K];
long long residual,exhausted,coarseNodes,leaves,scalarChecks,scalarSurvivors,profileSurvivors;
long long beforeProf,largestCost; int printed=0;
auto beginTime=chrono::steady_clock::now();
bool stop=false;
int mod(int a){return (a%5+5)%5;}
void patterns(int i,int rem,int x,int y,int s,int p,V&j){
 if(i==K){
  if(rem||x%3||y%3)return;
  int lam=0,form=0;
  for(int a=0;a<K;a++)if(j[a]%5){lam=j[a]%5;break;}
  if(lam)for(int a=K-1;a>=0;a--)form=5*form+j[a]*inv[lam]%5;
  P.push_back({j,int(s>=24),form,lam});return;
 }
 for(int z=0;z<=min(ms[i],rem);z++){j[i]=z;
  patterns(i+1,rem-z,x+z*(pos[i]%3),y+z*(pos[i]/3),s+sz[ms[i]][z]-1,p+pr[ms[i]][z]-1,j);
 }
}
struct Eq{V v;int mask;};
int transmask(int mask,int shift){int r=0;for(int a=0;a<5;a++)if(mask>>a&1)r|=1<<mod(a+shift);return r;}
bool solve(vector<Eq> E){
 // Substitute the most restrictive independent linear form. Substitution
 // removes a pivot from every other form, including all dependent forms.
 int best=-1;
 for(int i=0;i<(int)E.size();i++)if(E[i].mask!=31&&(best<0||pc[E[i].mask]<pc[E[best].mask]))best=i;
 if(best<0)return true;
 Eq b=E[best];E.erase(E.begin()+best);
 int v=0;while(v<K&&!b.v[v])v++;
 if(v==K)return (b.mask&1)&&solve(E);
 for(int z=0;z<5;z++)if(b.mask>>z&1){
  map<V,int> pool;bool valid=true;
  for(auto e:E){
   int a=e.v[v]*inv[b.v[v]]%5;
   for(int i=0;i<K;i++)e.v[i]=mod(e.v[i]-a*b.v[i]);
   e.mask=transmask(e.mask,-a*z);
   int f=0;while(f<K&&!e.v[f])f++;
   if(f==K){if(!(e.mask&1)){valid=false;break;}continue;}
   int u=inv[e.v[f]],nm=0;for(int i=0;i<K;i++)e.v[i]=e.v[i]*u%5;
   for(int r=0;r<5;r++)if(e.mask>>r&1)nm|=1<<(r*u%5);
   auto [q,n]=pool.emplace(e.v,nm);if(!n)q->second&=nm;
   if(!q->second){valid=false;break;}
  }
  if(valid){vector<Eq>N;for(auto &q:pool)if(q.second!=31)N.push_back({q.first,q.second});
   if(solve(N))return true;}
 }
 return false;
}
void scalar(){
 map<int,int> pool;
 for(const auto&t:P){
  int w=0,o=0,mask=1;bool zz=true;
  for(int i=0;i<K;i++){
   auto d=rows[ms[i]][sel[i]].d[t.j[i]];w+=d.lo;
   o+=max(pr[ms[i]][t.j[i]]-1,d.hi);zz&=d.z;
   mask=addm[mask][d.y];
  }
  if(zz)return;
  if(w<4&&(!t.big||o<4))continue;
  if(mask==31)return;
  if(!t.lam){if(mask&1)return;continue;}
  int allow=31;
  for(int z=0;z<5;z++)if(mask>>z&1)allow &= ~(1<<mod(-z*inv[t.lam]));
  auto [q,n]=pool.emplace(t.form,allow);if(!n)q->second&=allow;
  if(!q->second)return;
 }
 vector<Eq>E;
 for(auto q:pool){V v{};int f=q.first;for(auto&x:v){x=f%5;f/=5;}E.push_back({v,q.second});}
 scalarChecks++;
 if(!solve(E))return;
 scalarSurvivors++;
 if(printed++<12){
  cout<<"scalar-only survivor (not a candidate): ";
  for(int i=0;i<K;i++){
   cout<<pos[i]<<":";for(auto a:rows[ms[i]][sel[i]].h)cout<<a;cout<<" ";
  }cout<<endl;
 }
}
// Lower bounds for unassigned row histograms with remaining anchor budget b.
struct Bound{int v=5,lo=4,off=4;bool z=true,exists=false;};
Bound lb[9][9][4][9];
void visit(int depth,int budget){
 coarseNodes++;
 for(int f=depth;f<K;f++){int i=orderK[f];if(!lb[ms[i]][anchor[i]][budget][0].exists)return;}
 for(auto&t:P){
  int vert=0,lo=0,other=0;bool zz=true;
  for(int i=0;i<K;i++){
   int j=t.j[i];
   if(sel[i]>=0){
    auto d=rows[ms[i]][sel[i]].d[j];
    vert+=pc[d.y]-1;lo+=d.lo;other+=max(pr[ms[i]][j]-1,d.hi);zz&=d.z;
   }else{
    auto d=lb[ms[i]][anchor[i]][budget][j];
    vert+=d.v;lo+=d.lo;other+=d.off;zz&=d.z;
   }
  }
  if(zz||(vert>=4&&(lo>=4||(t.big&&other>=4))))return;
 }
 if(depth==K){leaves++;scalar();return;}
 int i=orderK[depth],m=ms[i];
 for(int a=0;a<(int)rows[m].size();a++){
  int cost=pc[rows[m][a].d[anchor[i]].y]-1;
  if(cost<=budget){sel[i]=a;visit(depth+1,budget-cost);}
 }
 sel[i]=-1;
}
void profile(){
 if(stop)return;
 P.clear();V j{};
 patterns(0,15,0,0,0,0,j);
 long long best=1LL<<60;
 for(auto&t:P)if(t.big){
  int n=0;for(int i=0;i<K;i++)n+=pr[ms[i]][t.j[i]]-1;
  if(n>=4)return;
  long long dp[4]={1,0,0,0};
  for(int i=0;i<K;i++){
   long long e[4]={};for(int a=0;a<4;a++)for(int b=0;b+a<4;b++)e[a+b]+=dp[a]*budgetCost[ms[i]][t.j[i]][b];
   copy(e,e+4,dp);
  }
  long long cost=accumulate(dp,dp+4,0LL);
  if(cost<best){best=cost;anchor=t.j;}
 }
 residual++;
 if(best==(1LL<<60)){
  // Without an aperiodicity-excluding anchor, cover all row histograms.
  anchor.fill(0);
 }
 largestCost=max(largestCost,best);
 sort(P.begin(),P.end(),[](auto&a,auto&b){
  if(a.big!=b.big)return a.big>b.big;
  return count(a.j.begin(),a.j.end(),0)<count(b.j.begin(),b.j.end(),0);
 });
 iota(orderK,orderK+K,0);
 sort(orderK,orderK+K,[&](int a,int b){
  auto score=[&](int i){int m=ms[i],j=anchor[i];return 10000*int(rows[m].size())/(1+budgetCost[m][j][0]+budgetCost[m][j][1]);};
  return score(a)>score(b);
 });
 sel.fill(-1);beforeProf=scalarSurvivors;visit(0,3);
 if(beforeProf==scalarSurvivors)exhausted++;else profileSurvivors++;
 if(residual%50==0)cout<<"progress "<<residual<<" exhausted "<<exhausted<<" scalar tuples left "<<scalarSurvivors<<endl;
 if(chrono::duration<double>(chrono::steady_clock::now()-beginTime).count()>215)stop=true;
}
void place(int i,int used,const vector<int>&H){
 if(stop)return;
 if(i==K){profile();return;}
 int z=i+1;while(z<K&&ms[z]==ms[i])z++;
 int avail=511^used;
 for(int u=avail;u;u=(u-1)&avail){
  if(__builtin_popcount((unsigned)u)!=z-i)continue;
  bool keep=true;for(int h:H)if(image[h][u]<u){keep=false;break;}
  if(!keep)continue;
  int p=i;for(int a=0;a<9;a++)if(u>>a&1)pos[p++]=a;
  vector<int>sub;for(int h:H)if(image[h][u]==u)sub.push_back(h);
  place(z,used|u,sub);
 }
}
void sizes(int i,int rem,int upper,const vector<int>&G){
 if(stop)return;
 if(i==K){if(!rem)place(0,0,G);return;}
 for(int m=(rem+K-i-1)/(K-i);m<=min(upper,rem-(K-i-1));m++){
  ms[i]=m;sizes(i+1,rem-m,m,G);
 }
}
int main(){
 int m;for(int a=0;a<32;a++)pc[a]=__builtin_popcount((unsigned)a);
 for(int a=0;a<32;a++)for(int b=0;b<32;b++)for(int x=0;x<5;x++)
 if(a>>x&1)addm[a][b]|=transmask(b,x);
 while(cin>>m){
  R r;for(auto &h:r.h)cin>>h;
  for(int j=0;j<=m;j++){auto&d=r.d[j];cin>>d.y>>d.lo>>d.hi>>d.z;}
  rows[m].push_back(r);
 }
 for(int m=1;m<=8;m++)for(auto&r:rows[m])for(int j=0;j<=m;j++){
  int c=pc[r.d[j].y]-1;if(c==4)continue;budgetCost[m][j][c]++;
  for(int b=c;b<4;b++)for(int u=0;u<=m;u++){
   auto &t=lb[m][j][b][u];auto d=r.d[u];t.exists=true;t.z&=d.z;
   t.v=min(t.v,pc[d.y]-1);t.lo=min(t.lo,d.lo);t.off=min(t.off,max(pr[m][u]-1,d.hi));
  }
 }
 int g=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)
 if((a*d-b*c)%3)for(int u=0;u<3;u++)for(int v=0;v<3;v++){
  for(int w=1;w<512;w++){int s=__builtin_ctz((unsigned)w),x=s%3,y=s/3;
   image[g][w]=image[g][w&(w-1)]|(1<<((a*x+b*y+u)%3+3*((c*x+d*y+v)%3)));
  }g++;
 }
 vector<int>G(g);iota(G.begin(),G.end(),0);sizes(0,29,8,G);
 cout<<"support6 stop="<<stop<<" residual profiles visited="<<residual<<" exhausted="<<exhausted
 <<" still open="<<profileSurvivors<<" histogram nodes="<<coarseNodes<<" leaves="<<leaves
 <<" scalar systems branched="<<scalarChecks<<" histogram tuples still open="<<scalarSurvivors
 <<" largest anchor cover="<<largestCost<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)/"test.cpp"; p.write_text(src)
    exe=str(Path(td)/"test")
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe],input="\n".join(data),text=True,timeout=265,check=True)
```
