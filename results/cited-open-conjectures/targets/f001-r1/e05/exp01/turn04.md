```python
from pathlib import Path
import tempfile, subprocess
from math import comb

# Compute the entire central Kostka vector. Encode a partition in the 12 x 22
# box by the occupied sites mu[11-i]+i, 0 <= i < 12. Multiplication by h_d
# moves an occupied site j to an empty j+1, or skips the move, visiting sites
# in *decreasing* order for a vertical strip, *increasing* for a horizontal
# strip except that consecutive particles must not follow one another. The
# increasing-order sweep has precisely that latter property.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <chrono>
using namespace std;
using T=__uint128_t;
using U=uint64_t;
const int H=17,N=1<<H,M=34,BASE=66;
int pc[N],wt[N],posi[N],off[18][301];
vector<int> masks[18];
struct E{int s,t;};
vector<E> he[18][16];
string dec(T v){
 if(!v)return "0";string s;
 while(v){s.push_back('0'+v%10);v/=10;}
 reverse(s.begin(),s.end());return s;
}
void init(){
 for(int i=1;i<N;i++){pc[i]=pc[i&(i-1)]+1;wt[i]=wt[i&(i-1)]+__builtin_ctz(i);}
 for(int i=0;i<N;i++)masks[pc[i]].push_back(i);
 for(int c=0;c<=H;c++){
  auto &v=masks[c];sort(v.begin(),v.end(),[](int a,int b){return wt[a]!=wt[b]?wt[a]<wt[b]:a<b;});
  int j=0;for(int s=0;s<=300;s++){while(j<int(v.size())&&wt[v[j]]<s)j++;off[c][s]=j;}
  for(j=0;j<int(v.size());j++)posi[v[j]]=j;
  for(j=0;j<int(v.size());j++)for(int b=0;b<16;b++)
   if(((v[j]>>b)&3)==1)he[c][b].push_back({j,posi[v[j]+(1<<b)]});
 }
}
int idx(int c,int s){return off[c][min(300,max(0,s))];}
struct R{int a=0,b=0;size_t p=0;};
struct V {
 vector<R> rows;vector<T> x;
 V(int s,int t,int fixed):rows(N){
  size_t len=0;int must=(1<<fixed)-1;
  for(int m=0;m<N;m++)if((m&must)==must && pc[m]<=12){
   int c=12-pc[m],k=wt[m]+17*c;
   int a=idx(c,s-k),b=idx(c,t-k+1);
   rows[m]={a,b,len};len+=b-a;
  }
  x.resize(len);
 }
 T& at(int m,int j){auto r=rows[m];return x[r.p+(j-r.a)];}
 T get(U key)const{
  int m=key&(N-1),j=posi[key>>H];auto r=rows[m];assert(r.a<=j&&j<r.b);
  return x[r.p+(j-r.a)];
 }
};
void add(T&a,T b){if(__builtin_add_overflow(a,b,&a)){fprintf(stderr,"Kostka overflow\n");abort();}}
V step(V const& in,int sum,int d,int f){
 V mid(sum,sum+d,f),out(sum+d,sum+d,f);
 for(int m=0;m<N;m++){
  auto r=in.rows[m]; if(r.a<r.b)copy_n(&in.x[r.p],r.b-r.a,&mid.at(m,r.a));
 }
 int must=(1<<f)-1;
 for(int b=f;b<16;b++)for(int m=must;m<N;m++)if((m&must)==must && ((m>>b)&3)==1){
  int z=m+(1<<b);auto a=mid.rows[m],c=mid.rows[z];int j=max(a.a,c.a),e=min(a.b,c.b);
  if(j<e){auto*p=&mid.at(m,j),*q=&mid.at(z,j);for(int i=0;i<e-j;i++)add(q[i],p[i]);}
 }
 for(int m=must;m<N;m++)if((m&must)==must && (m>>16)){
  int z=m^(1<<16);auto a=mid.rows[m],b=mid.rows[z];
  if(a.a==a.b||b.a==b.b)continue;
  auto &v=masks[12-pc[m]];
  for(int j=a.a;j<a.b;j++)if(!(v[j]&1)){
   int l=posi[v[j]|1]; if(b.a<=l&&l<b.b)add(mid.at(z,l),mid.at(m,j));
  }
 }
 for(int m=must;m<N;m++)if((m&must)==must){
  auto a=mid.rows[m],b=out.rows[m];if(b.a==b.b)continue;
  T* p=&mid.x[a.p];int c=12-pc[m];
  // Every high-half hop increases the high-half weight by exactly one.
  int lastsrc=idx(c,sum+d-wt[m]-17*c);
  for(int bit=0;bit<16;bit++){
   auto &v=he[c][bit];auto it=lower_bound(v.begin(),v.end(),a.a,[](E e,int j){return e.s<j;});
   for(;it!=v.end()&&it->s<lastsrc;it++)add(p[it->t-a.a],p[it->s-a.a]);
  }
  copy_n(&mid.at(m,b.a),b.b-b.a,&out.x[b.p]);
 }
 return out;
}
U packed(const vector<int>&mu){
 U k=0;for(int i=0;i<12;i++)k|=U(1)<<(mu[11-i]+i);return k;
}
int main(int argc,char**argv){
 init();int s=66;V v(s,s,12);v.at((1<<12)-1,0)=1;
 for(int r=1;r<=12;r++){
  int d=argc==13?atoi(argv[r]):11;
  auto start=chrono::steady_clock::now();
  v=step(v,s,d,12-r);s+=d;
  T mx=0;for(auto a:v.x)mx=max(mx,a);
  printf("r=%d shapes=%zu maxK=%s sec=%.2f\n",r,v.x.size(),dec(mx).c_str(),chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
 }
 vector<int> lam;for(int j=0;j<12;j++)lam.push_back(22-2*j);
 printf("K(staircase)=%s K(rectangle)=%s\n",dec(v.get(packed(lam))).c_str(),dec(v.get(packed(vector<int>(12,11)))).c_str());
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"k.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-march=native","k.cpp","-o","k"],cwd=p,check=True)
    subprocess.run(["./k"],cwd=p,check=True)
```
