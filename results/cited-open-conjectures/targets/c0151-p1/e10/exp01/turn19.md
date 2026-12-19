```python
import itertools, subprocess, tempfile, hashlib, time
from pathlib import Path
from collections import Counter
import networkx as nx
import sympy as sp

# Stronger linear projection of the stationarity lift. For independent I,
# put s=w(I), t=w(N(I)), E=sum_{i in I} w_i d_i, and
# X_ij=w_i w_j H_ij^2/p. X is PSD, nonnegative, and X1=w.
# If b=X(I,N(I)), its 2x2 compression gives
# b^2 <= X(I,I) X(N,N) <= (s-b)(t-b), hence b <= st/(s+t).
# Row stationarity and Cauchy give p*s^2 <= b*E, and E<=st.
# Thus t^2 > (4/9)(s+t). Also t<=1-s, so s<1/3.
# The chord of (2/9)(1+sqrt(1+9s)) on [0,1/3] yields 9t>4+6s.
# This row is valid for EVERY spanning subgraph if I and N(I) are
# taken in the completion: I stays independent and t can only grow.
s=sp.symbols("s")
assert sp.expand((4+6*s)**2-4*(9*s+4+6*s))==36*s**2-12*s
tops=list(map(int,"""2184904627632 4346439257856 4385001876236 4385010472608 4385023114113 4387267024468 6558396442272 6571249433008 6575523036033 7126317914032 7677177229088 7683544307360 8211434748817 8761731442096 8761731698432 8761731702272 8770271172256 8774532585120 8778793997984 8778802699936 8778810900416 8778810904320 8778811406400 8778812076800 8778844994560 8778845249536 8778845503488 8783055410848 8787333730048 8787334902528 8791595644992 8795621685312 10956301846840 13185314682944 14282728009504 15341454872320 15354339914496 15388632544000 15390778846976 15392390626048 16440932425216 16490290969152 16492186794056 17029310233472 17041120022304 17041120024224 17041120524384 17441643420320 17454243361537 17591932671648 17591949577984 17591950080064 17591950750464 17591983923200 17591984177152 19735357797120 19750397605296 20843458427456 20878771271572 21942970923904 21947248930816 21964428926976 23036054259120 24163452055552 24163452182528 24167629709824 24167755395840 25260823902984 25260836485512 27442550840992 27442616925344 27442651265696 27993484775180 27996605851296 27996668162816 28531366817536 28531442498304 28546449142496 28546449205984 28546486977968 28548496478720 28548563333632 28548563524096 28548622101248 28548622323456 28548630045184 28548630172160 28548630616576 28548630680064 29626583478016 31829834590080 35119720213248 35119728808448 35119787782912 35119916596096 35123499071489 35124040425472 35124106167296 35124182675456 35124190928896 35132714778624 35132731293696 35132764323840""".split()))
def graph(g):
    G=nx.Graph();G.add_nodes_from(range(10))
    G.add_edges_from((i,j) for j in range(10) for i in range(j)
                     if (g>>(j*(j-1)//2+i))&1)
    return G
def quotient(g):
    G=graph(g);seen={}
    for i in G:seen.setdefault(frozenset(G[i]),i)
    return G.subgraph(seen.values()).copy()
closed=[8761731442096,4346439257856,14282728009504,27442616925344,
        23036054259120,2184904627632,4385001876236,6558396442272,
        7126317914032,10956301846840,27996605851296]
qs=[quotient(g) for g in closed]
covered={g for g in tops if any(nx.is_isomorphic(quotient(g),H) for H in qs)}
assert len(covered)==40
print("certified initial completion IDs",sorted(covered),flush=True)

# Also produce a short, independently checkable exact certificate for
# the closest actual rewiring seed. Test its chromatic number, rather
# than mistaking a nearly tight 3-colorable graph for a residual core.
g=12918086844390;b=[171,27,1,135,1,1,1,332,332,1];G=graph(g)
ind=[t for t in range(1024) if not any(t>>i&t>>j&1 for i,j in G.edges)]
two={x|y for x in ind for y in ind}
colors=next(((x,y,1023^(x|y)) for x in ind for y in ind
             if not x&y and (1023^(x|y)) in ind),None)
m=sum(b[i]*b[j] for i,j in G.edges);n=sum(b)
print("actual near miss: ID, n,m,omega,color masks, 4n^2-12m",
      g,n,m,max(map(len,nx.find_cliques(G))),colors,4*n*n-12*m,flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;using U=uint64_t;using Z=__int128_t;using R=array<int,10>;
int pc(int v){return __builtin_popcount(v);}int lo(int v){return __builtin_ctz(v);}
int ec(U v){return __builtin_popcountll(v);}
string fmt(Z x){if(x<0)return "-"+fmt(-x);string s;
 do{s.push_back('0'+int(x%10));x/=10;}while(x);reverse(s.begin(),s.end());return s;}
R decode(U c){R a{};for(int j=1,k=0;j<10;j++)for(int i=0;i<j;i++,k++)if(c>>k&1)
 {a[i]|=1<<j;a[j]|=1<<i;}return a;}
void ref(const R&a,R&p,int&k){for(int s=0;s<k;s++)for(int t=0;t<k;t++){
 int cell=p[t];if(!(cell&(cell-1)))continue;int b[11]={},l=0;
 for(int z=cell;z;z&=z-1)b[pc(a[lo(z)]&p[s])]|=z&-z;
 for(int z:b)l+=(z!=0);if(l==1)continue;
 for(int j=k-1;j>t;j--)p[j+l-1]=p[j];int h=t;for(int z:b)if(z)p[h++]=z;
 k+=l-1;ref(a,p,k);return;}}
U canon(const R&a,R p,int k){ref(a,p,k);
 if(k==10){U c=0;for(int j=1,h=0;j<10;j++)for(int i=0;i<j;i++,h++)
 if(a[lo(p[j])]&p[i])c|=U(1)<<h;return c;}
 int t=-1;for(int j=0;j<k;j++)if(pc(p[j])>1&&(t<0||pc(p[j])<pc(p[t])))t=j;
 int seen=0;U best=~U(0);for(int z=p[t];z;z&=z-1){
 int i=lo(z),bit=1<<i;bool twin=false;for(int v=seen;v;v&=v-1){int j=lo(v);
 if(((a[i]^a[j])&~(bit|1<<j))==0){twin=true;break;}}if(twin)continue;seen|=bit;
 R q=p;for(int j=k-1;j>t;j--)q[j+1]=q[j];q[t]=bit;q[t+1]=p[t]^bit;
 best=min(best,canon(a,q,k+1));}return best;}
bool col(const R&a,int left,int x=0,int y=0,int z=0){
 if(!left)return true;int i=-1,best=-1;for(int t=left;t;t&=t-1){int j=lo(t),b=a[j];
 int s=16*((bool)(b&x)+(bool)(b&y)+(bool)(b&z))+pc(b&left);if(s>best){i=j;best=s;}}
 int b=a[i],bit=1<<i,L=left^bit;return (!(b&x)&&col(a,L,x|bit,y,z))||
 (x&&!(b&y)&&col(a,L,x,y|bit,z))||(y&&!(b&z)&&col(a,L,x,y,z|bit));}
bool conn(const R&a,bool comp){int seen=1,todo=1;while(todo){int i=lo(todo);todo&=todo-1;
 int x=(comp?~a[i]:a[i])&1023&~seen;todo|=x;seen|=x;}return seen==1023;}
struct Row{R h;int typ,i,j,r,s;};
R addable(const R&a){R ad{};for(int i=0;i<10;i++)for(int j=0;j<i;j++)if(!(a[i]>>j&1)){
 int c=a[i]&a[j];bool blk=false;for(int t=c;t&&!blk;t&=t-1)blk=(c&a[lo(t)])!=0;
 if(!blk){ad[i]|=1<<j;ad[j]|=1<<i;}}return ad;}
vector<Row> flux(const R&a){
 vector<Row> rs;bool ind[1024];int nb[1024];ind[0]=true;nb[0]=0;
 for(int t=1;t<1024;t++){int b=t&(t-1),i=lo(t);ind[t]=ind[b]&&!(b&a[i]);
  if(!ind[t])continue;nb[t]=nb[b]|a[i];R h;
  for(int j=0;j<10;j++)h[j]=9*(nb[t]>>j&1)-4-6*(t>>j&1);
  rs.push_back({h,0,t,0,0,0});}return rs;
}
void signs(vector<Row>&rs,const R&a){
 R ad=addable(a);
 for(int i=0;i<10;i++)for(int j=0;j<i;j++)if(ad[i]>>j&1)
  for(auto [r,s]:{pair<int,int>{1,1},{1,2},{2,1},{1,3},{3,1},{2,3},{3,2}}){
   R h;for(int k=0;k<10;k++){int u=r*(a[i]>>k&1)-s*(a[j]>>k&1);
    h[k]=9*u*u-16*(r*r*(i==k)+s*s*(j==k));}rs.push_back({h,1,i,j,r,s});}
 for(int i=0;i<10;i++)for(int t=ad[i];t;t&=t-1)for(int z=t&(t-1);z;z&=z-1)
  for(int r:{1,2}){int j=lo(t),l=lo(z);R h;for(int k=0;k<10;k++){
   int u=r*(a[i]>>k&1)-(a[j]>>k&1)-(a[l]>>k&1);h[k]=9*u*u-16*r*r*(k==i);}
   rs.push_back({h,2,i,j,r,l});}
}
struct Proof{vector<int> ix;vector<Z> y;};
bool check(const vector<Row>&rs,const Proof&p){
 bool pos=false;for(Z v:p.y){if(v<0||v>(Z(1)<<112))return false;pos|=v>0;}
 if(!pos)return false;for(int k=0;k<10;k++){Z s=0;for(int j=0;j<(int)p.ix.size();j++)
 s+=p.y[j]*rs[p.ix[j]].h[k];if(s>0)return false;}return true;
}
// Minor orders <=10, entries <=300: even 10!*300^10 < 2^105.
// The subset determinant never squares large minors.
Z det(const array<R,10>&a,int n,int unit=-1){
 Z dp[1024]={1};for(int m=1;m<(1<<n);m++){int i=pc(m)-1;Z x=0;
 for(int z=m;z;z&=z-1){int j=lo(z);Z v=dp[m^(1<<j)]*(j==unit?1:a[i][j]);
 if(pc(m>>(j+1))&1)x-=v;else x+=v;}dp[m]=x;}return dp[(1<<n)-1];
}
bool exclude(const vector<Row>&rs,Proof&f){
 int m=rs.size(),C=1;for(auto&r:rs)for(int v:r.h)C=max(C,1-v);
 vector<double> dat(11*(m+1));auto row=[&](int i){return dat.data()+i*(m+1);};
 int bas[10];vector<int>var(m);iota(var.begin(),var.end(),0);
 for(int i=0;i<10;i++){bas[i]=m+i;row(i)[m]=1;for(int j=0;j<m;j++)row(i)[j]=C+rs[j].h[i];}
 fill(row(10),row(10)+m,-1.);
 for(int it=0;it<110;it++){
  double*obj=row(10);if(C*obj[m]>1+1e-8)break;int s=-1,r=-1;
  for(int j=0;j<m;j++)if(obj[j]<-1e-10&&(s<0||obj[j]<obj[s]-1e-12))s=j;if(s<0)break;
  for(int i=0;i<10;i++)if(row(i)[s]>1e-11){if(r<0){r=i;continue;}
   double v=row(i)[m]*row(r)[s]-row(r)[m]*row(i)[s];
   if(v< -1e-13||(abs(v)<1e-13&&bas[i]<bas[r]))r=i;}if(r<0)return false;
  double*rr=row(r);double piv=rr[s];for(int j=0;j<=m;j++)if(j!=s)rr[j]/=piv;rr[s]=1/piv;
  for(int i=0;i<11;i++)if(i!=r){double*ri=row(i);double e=ri[s];
   if(abs(e)>1e-16)for(int j=0;j<=m;j++)if(j!=s)ri[j]-=e*rr[j];ri[s]=-e/piv;}
  swap(var[s],bas[r]);
 }
 if(C*row(10)[m]<1-1e-8)return false;f={};int tight=1023;
 for(int i=0;i<10;i++)if(bas[i]<m){
  f.ix.push_back(bas[i]);f.y.push_back(llround(row(i)[m]*1e12));
 }else tight^=1<<(bas[i]-m);
 if(check(rs,f))return true;int t=f.ix.size();if(!t)return false;array<R,10>a{};
 for(int z=tight,i=0;z;z&=z-1,i++)for(int j=0;j<t;j++){
  a[i][j]=C+rs[f.ix[j]].h[lo(z)];assert(0<a[i][j]&&a[i][j]<=300);}
 Z den=det(a,t);if(!den)return false;for(int j=0;j<t;j++)f.y[j]=(den>0?1:-1)*det(a,t,j);
 return check(rs,f);
}
int main(){
 auto start=chrono::steady_clock::now();unordered_map<U,int> lev[46];unordered_set<U>sat;
 U id;int mask;while(cin>>id>>mask){sat.insert(id);lev[ec(id)][id]=mask;}
 int total[4]={};bool printed[4]={};ofstream manifest("manifest");ofstream proof("proof");
 for(int m=33;m>=18;m--){
  if(lev[m].empty())continue;vector<pair<U,int>> sorted(lev[m].begin(),lev[m].end());
  sort(sorted.begin(),sorted.end());lev[m].clear();int count[4]={};vector<U> open;
  for(auto [g,cover]:sorted){R a=decode(g);if(col(a,1023))continue;
   bool twin=false;for(int i=0;i<10;i++)for(int j=0;j<i;j++)twin|=a[i]==a[j];
   bool hard=!sat.count(g)&&!twin&&conn(a,0)&&conn(a,1);
   int level=cover?0:3;vector<Row>rs;Proof p;
   if(!cover){rs=flux(a);if(exclude(rs,p)){cover=2;level=1;}
    else if(hard){signs(rs,a);if(exclude(rs,p))level=2;}
    if(level==1||level==2){proof<<g<<":";for(int k=0;k<(int)p.ix.size();k++)if(p.y[k]){
      auto&r=rs[p.ix[k]];proof<<" "<<r.typ<<","<<r.i<<","<<r.j<<","<<r.r<<","<<r.s<<","<<fmt(p.y[k]);}
     proof<<"\n";
     if(!printed[level]&&hard){printed[level]=true;cout<<"sample proof "<<g<<":";
      for(int k=0;k<(int)p.ix.size();k++)if(p.y[k]){
       auto&r=rs[p.ix[k]];cout<<" ("<<r.typ<<","<<r.i<<","<<r.j<<","<<r.r<<","<<r.s<<","<<fmt(p.y[k])<<")";}
      cout<<endl;}
    }
   }
   if(hard){count[level]++;manifest<<g<<" "<<level<<"\n";if(level==3)open.push_back(g);}
   if(m>18){for(U z=g;z;z&=z-1){U c=g^(z&-z);R b=decode(c);
     if(col(b,1023))continue;R q{};q[0]=1023;U h=canon(b,q,1);
     lev[m-1][h]|=cover;}}
  }
  cout<<"edges "<<m<<" inherited, new monotone, fixed sign, open:";
  for(int j=0;j<4;j++){total[j]+=count[j];cout<<" "<<count[j];}
  if(!open.empty())cout<<" first/last open "<<open.front()<<" "<<open.back();
  cout<<endl;
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>208){
   cout<<"stopped after complete stratum "<<m<<endl;break;}
 }
 cout<<"total";for(int v:total)cout<<" "<<v;cout<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"last.cpp";p.write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(p),"-o",d+"/last"],check=True)
    subprocess.run([d+"/last"],cwd=d,input="".join(f"{g} {int(g in covered)}\n" for g in tops),
                   text=True,check=True,timeout=269)
    for name in ("manifest","proof"):
        h=hashlib.sha256();lines=0
        with (Path(d)/name).open("rb") as f:
            for chunk in iter(lambda:f.read(1048576),b""):
                h.update(chunk);lines+=chunk.count(b"\n")
        print(name,"records",lines,"sha256",h.hexdigest(),flush=True)
```
