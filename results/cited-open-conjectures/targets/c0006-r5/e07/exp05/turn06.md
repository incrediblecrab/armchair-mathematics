```python
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using Word=vector<int>;
using U=unsigned long long;
using Clock=chrono::steady_clock;
bool blue(int x,int y){int d=abs(x-y);return d<=3||d>=8;}
constexpr int M=24;
struct Score { U target,sub; };
template<int E> Score score(const Word& w){
 // At each blue edge the sums already accumulated in its row and column
 // extend opposite orientations. Only left-starting copies enter the score.
 U col[48][M]={},total=0,sub=0;
 for(int i=int(w.size())-2;i>=0;i--){
  U row[M]={};
  for(int j=i+1;j<int(w.size());j++)if(blue(w[i],w[j])){
   U *c=col[j];
   total+=c[E-1];sub+=c[E-2];
   for(int k=E-1;k>=3;k--){row[k]+=c[k-1];c[k]+=row[k-1];}
   row[2]++;c[2]++;
  }
 }
 return {total,sub};
}
template<int E> void test(array<int,11> weights,int seq,int sec){
 mt19937 gen(413600+seq);
 auto randn=[&](int n){return int(gen()%n);};
 auto unif=[&](){return (double(gen())+.5)/4294967296.;};
 auto energy=[](Score a){return log1p((double)a.target)+.02*log1p((double)a.sub);};
 auto better=[](Score a,Score b){return a.target!=b.target?a.target<b.target:a.sub<b.sub;};
 Word raw,H;for(int x=0;x<11;x++){
  for(int z=0;z<weights[x];z++)raw.push_back(x);
  if(weights[x]>=5)H.push_back(x);
 }
 vector<Word> maps;
 do{
  bool ok=true;for(int i=0;i<5;i++)for(int j=0;j<i;j++)
   if(blue(H[i],H[j])!=(i-j==1||i-j==4))ok=false;
  if(ok)maps.push_back(H);
 }while(next_permutation(H.begin(),H.end()));
 assert(maps.size()==10);
 auto seed=[&](){
  Word p;auto h=maps[randn(maps.size())];
  for(char c:string("001010114414442423232323"))p.push_back(h[c-'0']);
  for(int x:h){
   while(count(p.begin(),p.end(),x)>weights[x]){
    int j=randn(p.size());if(p[j]==x)p.erase(p.begin()+j);
   }
   while(count(p.begin(),p.end(),x)<weights[x]){
    int j=randn(p.size());if(p[j]==x)p.insert(p.begin()+j,x);
   }
  }
  Word small;for(int x=0;x<11;x++)if(weights[x]<5)
   for(int r=0;r<weights[x];r++)small.push_back(x);
  shuffle(small.begin(),small.end(),gen);
  for(int x:small){
   vector<int> gaps(p.size()+1);iota(gaps.begin(),gaps.end(),0);
   shuffle(gaps.begin(),gaps.end(),gen);
   Score best={~0ull,~0ull};int g=-1;
   for(int j:gaps){
    p.insert(p.begin()+j,x);Score s=score<E>(p);p.erase(p.begin()+j);
    if(better(s,best)){best=s;g=j;}
   }
   p.insert(p.begin()+g,x);
  }
  return p;
 };
 Word bestword;Score bs={~0ull,~0ull};long long eval=0;int restarts=0;
 vector<pair<Score,Word>> pool;
 auto end=Clock::now()+chrono::seconds(sec);
 while(Clock::now()<end&&bs.target){
  Word w;
  if(restarts%7==6){w=raw;shuffle(w.begin(),w.end(),gen);}
  else if(restarts%4==0||pool.empty())w=seed();
  else w=pool[randn(pool.size())].second;
  int n=w.size();Score cur=score<E>(w),ls=cur;Word local=w;
  double val=energy(cur),hot=.07+.40*unif();
  for(int step=0;step<7200&&bs.target;step++){
   if((step&511)==0&&Clock::now()>=end)break;
   Word v=w;int i=randn(n),j=randn(n);
   if(i==j)continue;
   switch(randn(10)){
    case 0:case 1:case 2:swap(v[i],v[j]);break;
    case 3:if(i>j)swap(i,j);reverse(v.begin()+i,v.begin()+j+1);break;
    case 4:{
     if(i>j)swap(i,j);
     int m=i+randn(j-i+1);rotate(v.begin()+i,v.begin()+m,v.begin()+j+1);
     break;
    }
    default:{
     int x=v[i];v.erase(v.begin()+i);v.insert(v.begin()+j,x);break;
    }
   }
   if(v==w)continue;
   Score s=score<E>(v);eval++;
   if(better(s,ls)){ls=s;local=v;}
   if(better(s,bs)){bs=s;bestword=v;}
   double z=energy(s),temp=hot*exp(-4.2*(step/7200.0));
   if(z<=val||unif()<exp((val-z)/temp)){val=z;cur=s;w.swap(v);}
  }
  if(better(ls,bs)){bs=ls;bestword=local;}
  bool dup=false;for(auto &u:pool)dup|=u.second==local;
  if(!dup){
   pool.push_back({ls,local});
   sort(pool.begin(),pool.end(),[&](const auto& a,const auto& b){return better(a.first,b.first);});
   if(pool.size()>12)pool.pop_back();
  }
  ++restarts;
 }
 // Independent interval recurrence, fresh arrays for each exact length.
 int n=bestword.size(),longest=1,tr=0,edges=0;
 U L[48][48]={},R[48][48]={},A[48][48],B[48][48],counts[49]={};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  bool b=blue(bestword[i],bestword[j]);L[i][j]=R[i][j]=b;edges+=!b;counts[2]+=b;
  for(int h=i+1;h<j;h++)tr+=!b&&!blue(bestword[i],bestword[h])&&!blue(bestword[h],bestword[j]);
 }
 for(int k=3;k<=n;k++){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   A[i][j]=B[i][j]=0;
   if(blue(bestword[i],bestword[j]))for(int h=i+1;h<j;h++){
    A[i][j]+=R[h][j];B[i][j]+=L[i][h];
   }
   counts[k]+=A[i][j];
  }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){L[i][j]=A[i][j];R[i][j]=B[i][j];}
  if(!counts[k])break;
  longest=k;
 }
 assert(bs.target==counts[E]&&bs.sub==counts[E-1]&&tr==0);
 printf("case %d N=%d tested moves=%lld restarts=%d red=%d triangles=%d best order: longest=%d AP%d=%llu AP%d=%llu\n",
 seq,n,eval,restarts,edges,tr,longest,E-1,counts[E-1],E,counts[E]);fflush(stdout);
 if(!bs.target){
  printf("COUNTEREXAMPLE ");for(int x:bestword)printf("%X",x);puts("");exit(0);
 }
}
int main(){
 test<15>({5,1,6,1,6,1,6,1,6,1,1},1,40);
 test<15>({5,6,1,1,6,1,6,1,6,1,1},2,40);
 test<15>({1,1,6,6,1,1,6,6,1,1,5},3,40);
 test<18>({8,7,1,1,8,7,1,1,7,1,1},4,42);
 test<18>({8,1,7,1,8,1,7,1,7,1,1},5,42);
 test<18>({7,2,7,1,7,1,7,2,7,1,1},6,42);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],check=True,timeout=275)
```
