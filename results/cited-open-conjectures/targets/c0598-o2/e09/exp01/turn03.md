```python
import subprocess, tempfile
from pathlib import Path
import networkx as nx

source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t;
using G=vector<U>;
int wt(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
#define EACH(j,s) for(U b##j=(s);b##j;b##j&=b##j-1) for(int j=idx(b##j),once##j=1;once##j;once##j=0)
U full(int n){return (1u<<n)-1;}
int deg(const G&A){int d=0;for(U a:A)d=max(d,wt(a));return d;}
bool fold(const G&A){for(int i=0;i<(int)A.size();i++)for(int j=0;j<(int)A.size();j++)if(i!=j&&!(A[i]&~(A[j]|1u<<j)))return true;return false;}
G add(G A,U x){U b=1u<<A.size();EACH(i,x)A[i]|=b;A.push_back(x);return A;}
U comp(const G&A,U s){U f=s&-s,r=0;while(f){r|=f;U g=0;EACH(i,f)g|=A[i];f=g&s&~r;}return r;}
bool recpath(const G&A,int i,U a,int k){U z=A[i]&a;if(k==1)return z;EACH(j,z)if(recpath(A,j,a&~A[i],k-1))return true;return false;}
bool path(const G&A){U F=full(A.size());for(int i=0;i<(int)A.size();i++)if(recpath(A,i,F^(1u<<i),5))return true;return false;}
vector<U> extensions(const G&A,int d){
 int n=A.size();U F=full(n),high=F>>6,usable=F;
 vector<uint64_t> ok(high+1,~uint64_t(0));
 static uint64_t bit[6];static bool init=false;
 if(!init){for(int i=0;i<6;i++)for(int j=0;j<64;j++)if(j&(1<<i))bit[i]|=uint64_t(1)<<j;init=true;}
 auto forbid=[&](U T,U p){
  uint64_t m=~uint64_t(0);EACH(j,T&63)m&=p&(1u<<j)?bit[j]:~bit[j];
  U free=high&~(T>>6),h=p>>6;
  for(U a=free;;a=(a-1)&free){ok[a|h]&=~m;if(!a)break;}
 };
 for(int i=0;i<n;i++)if(wt(A[i])>=d)usable^=1u<<i;
 for(U t=31;t<=F;){
  U T=t,lo=t&-t,v=t+lo;t=v+(((v^t)/lo)>>2);
  U ends=0;bool bad=false;
  EACH(i,T){int k=wt(A[i]&T);if(k>2){bad=true;break;}if(k<2)ends|=1u<<i;}
  if(bad||!ends)continue;
  U first=(1u<<idx(ends)),f=first,c=0;
  while(f){c|=f;U g=0;EACH(i,f)g|=A[i];f=g&T&~c;}
  if(c==T){EACH(i,ends)forbid(T,1u<<i);continue;}
  U rem=T^c,e2=ends&rem;
  if(!e2||comp(A,rem)!=rem)continue;
  EACH(i,ends&c)EACH(j,e2)forbid(T,(1u<<i)|(1u<<j));
 }
 vector<U>K;
 for(U x=usable;x;x=(x-1)&usable)if(wt(x)<=d&&(ok[x>>6]&(uint64_t(1)<<(x&63))))K.push_back(x);
 return K;
}
bool res(const G&A,U region){
 int n=A.size();U N[25],S[25][25],B[25][25],T[25][25],F=full(n);
 for(int i=0;i<n;i++)N[i]=A[i]|(1u<<i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(S[i][j]=region&~(N[i]|N[j])))return false;
 for(;;){
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){U a=S[i][j];EACH(k,S[i][j])a|=N[k];B[i][j]=B[j][i]=a;}
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){U z=F;EACH(k,N[i])z&=B[k][j];T[i][j]=z;}
  bool change=false;
  for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
   U z=S[i][j];EACH(k,N[j])z&=T[i][k];if(!z)return false;
   change|=z!=S[i][j];S[j][i]=S[i][j]=z;
  }
  if(!change)return true;
 }
}
void canonrec(const G&A,G c,G&best){
 for(size_t p=0;p<c.size();p++){
  U spl=c[p];bool changed=false;G nc;
  for(U s:c){
   if(!(s&(s-1))){nc.push_back(s);continue;}
   U buckets[25]={};EACH(i,s)buckets[wt(A[i]&spl)]|=1u<<i;
   int k=0;for(U b:buckets)if(b){nc.push_back(b);k++;}changed|=k>1;
  }
  if(changed){c.swap(nc);p=size_t(-1);}
 }
 int q=-1;
 for(int j=0;j<(int)c.size();j++)if(wt(c[j])>1&&(q<0||wt(c[j])<wt(c[q])))q=j;
 if(q<0){
  G val(c.size());
  for(int i=0;i<(int)c.size();i++)for(int j=0;j<(int)c.size();j++)if(A[idx(c[i])]&c[j])val[i]|=1u<<j;
  if(best.empty()||val<best)best.swap(val);return;
 }
 U tried=0,s=c[q];
 EACH(i,s){
  bool twin=false;EACH(j,tried)if(!((A[i]^A[j])&~((1u<<i)|(1u<<j)))){twin=true;break;}
  if(twin)continue;
  U b=1u<<i;tried|=b;G next=c;next[q]=b;next.insert(next.begin()+q+1,s^b);canonrec(A,next,best);
 }
}
G canon(const G&A){G best;canonrec(A,{full(A.size())},best);return best;}
string g6(const G&A){
 string s(1,char(63+A.size()));int b=0,k=0;
 for(int j=1;j<(int)A.size();j++)for(int i=0;i<j;i++){b=2*b+bool(A[j]&(1u<<i));if(++k==6){s+=char(63+b);b=k=0;}}
 if(k)s+=char(63+(b<<(6-k)));return s;
}
G make(const G&A,const vector<U>&m){G B=add(A,0);for(U x:m)B=add(B,x|(1u<<A.size()));return B;}
struct Stats{long long cores=0,one=0,hard=0,nonedge=0,first=0,last=0,left=0;};
void test(const G&A,int d,Stats&s){
 int h=A.size();U F=full(h);s.cores++;
 vector<U>M;
 for(U x:extensions(A,d))if(wt(x)<d){
  G B=make(A,{x});
  if(!recpath(B,h,full(B.size())^(1u<<h),5)){
   s.one++;if(res(B,F))M.push_back(x);
  }
 }
 int n=M.size();s.hard+=n;if(!n)return;
 vector<vector<int>> E(n,vector<int>(n));
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){G B=make(A,{M[i],M[j]});if(deg(B)<=d&&!path(B)){E[i][j]=E[j][i]=1;s.nonedge++;}}
 vector<int> live(n,1);bool initial=true;
 for(;;){
  auto next=live;
  for(int a=0;a<n;a++)if(live[a]){
   U x=M[a];bool ok=false;
   for(U rem=F^x;rem&&!ok;){
    U C=comp(A,rem);rem^=C;bool all=true;
    EACH(i,x){
     if(!(A[i]&C))continue;
     bool yes=false;
     for(U r=C&~A[i];r&&!yes;){
      U Q=comp(A,r);r^=Q;
      for(int y=0;y<n&&!yes;y++)if(live[y]&&E[a][y]&&(M[y]&Q)&&!(M[y]&(1u<<i)))
       for(int z=0;z<=y&&!yes;z++)if(live[z]&&E[a][z]&&E[y][z]&&(M[z]&Q)&&!(M[z]&(1u<<i))){
        G B=make(A,{x,M[y],M[z]});yes=deg(B)<=d&&!path(B);
       }
     }
     if(!yes){all=false;break;}
    }
    ok=all;
   }
   next[a]=ok;
  }
  int count=0;for(int a:next)count+=a;
  if(initial)s.first+=count;initial=false;
  if(live==next){s.last+=count;if(count){s.left++;cout<<"LIVE "<<d<<" "<<g6(A);for(int i=0;i<n;i++)if(live[i])cout<<" "<<M[i];cout<<endl;}break;}
  live.swap(next);
 }
}
int main(){
 map<int,set<G>> seeds;
 int k;while(cin>>k){G A(k);for(U&a:A)cin>>a;seeds[k].insert(canon(A));}
 set<G>P;
 for(int n=10;n<=17;n++){
  int d=min(9,23-n);set<G>K=seeds[n];long long tested=0;
  for(const G&A:P)if(deg(A)<=d)for(U x:extensions(A,d)){
   G B=add(A,x);tested++;
   if(res(B,full(n)))K.insert(canon(B));
  }
  P.swap(K);
  map<pair<int,bool>,int> counts;for(auto&A:P)counts[{deg(A),fold(A)}]++;
  cout<<"census "<<n<<" tested "<<tested<<" total "<<P.size()<<" degree,folded:count";
  for(auto p:counts)cout<<" "<<p.first.first<<","<<p.first.second<<":"<<p.second;cout<<endl;
  if(n>=14){
   Stats s;
   for(auto&A:P)if(n>14||!fold(A))test(A,d,s);
   cout<<"test d="<<d<<" cores P6single resistant nonedge firstExit stableExit liveCores: "<<s.cores<<" "<<s.one<<" "<<s.hard<<" "<<s.nonedge<<" "<<s.first<<" "<<s.last<<" "<<s.left<<endl;
   if(n==14)for(auto&A:P)if(!fold(A))cout<<"seed14 "<<g6(A)<<endl;
  }
 }
}
'''
seeds = [nx.petersen_graph()] + [nx.from_graph6_bytes(s) for s in (b"M@Q?wxdXdQtSsTsi?", b"M??HiidpbpvIugyo?")]
inp = "".join(str(len(g))+" "+" ".join(str(sum(1<<j for j in g[i])) for i in range(len(g)))+"\n" for g in seeds)
with tempfile.TemporaryDirectory(dir=".") as t:
    main=Path(t)/"main.cpp"; exe=Path(t)/"main"
    main.write_text(source)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(main),"-o",str(exe)],check=True)
    try:
        subprocess.run([str(exe.resolve())],input=inp,text=True,timeout=281,check=True)
    except subprocess.TimeoutExpired:
        print("Time limit; only completed census lines are counted.")
```
