```python
from pathlib import Path
import tempfile, subprocess, shutil
w = Path(tempfile.mkdtemp(prefix="egz18_"))
print("workspace", w, "compiler", shutil.which("g++"), flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using P = array<int,5>;
using V = array<int,32>;
using F = array<int,19>;
using U = uint64_t;
struct Orbit {unsigned s; int n;};
vector<Orbit> orbits(){
 vector<unsigned char> seen(1u<<25); vector<Orbit> out;
 for(unsigned holes=127;holes<(1u<<25);){
  unsigned s=((1u<<25)-1)^holes;
  if(!seen[s]){
   vector<unsigned> st={s}; seen[s]=1; int n=0;
   while(!st.empty()){
    unsigned x=st.back();st.pop_back();++n;
    auto put=[&](unsigned y){if(!seen[y]){seen[y]=1;st.push_back(y);}};
    for(int i=0;i<3;i++){
     unsigned t=((x>>(5*i))^(x>>(5*i+5)))&31;
     put(x^(t<<(5*i))^(t<<(5*i+5)));
     unsigned v=((x>>i)^(x>>(i+1)))&0x108421u;
     put(x^(v<<i)^(v<<(i+1)));
    }
    unsigned y=0;
    for(int i=0;i<25;i++) y|=((x>>i)&1u)<<(5*(i%5)+i/5);
    put(y);
   }
   out.push_back({s,n});
  }
  unsigned t=holes&-holes,z=holes+t;holes=z+(((holes^z)/t)>>2);
 }
 int n=0;for(auto o:out)n+=o.n;assert(n==480700);return out;
}
struct Bank{
 int q,T;vector<P> m;vector<V> sums;vector<vector<vector<U>>> keep;
 Bank(int mod,bool full=false,int minus=0):q(mod),T(6*q){
  for(int a=0;a<q;a++){
   if(!full && a!=0 && 2*a!=q)continue;
   P p;for(int i=0;i<5;i++)p[i]=((i==4?-2:i==minus?-1:1)*a+2*q)%q;
   auto rec=[&](auto&&self,int i,int left)->void{
    if(i==4){if(left>=p[4] && (left-p[4])%q==0){auto v=p;v[4]=left;m.push_back(v);}return;}
    int b=p[i];for(int u=b;u<=left;u+=q){p[i]=u;self(self,i+1,left-u);}p[i]=b;
   };rec(rec,0,T);
  }
  stable_sort(m.begin(),m.end(),[&](P x,P y){auto score=[&](P v){int z=0;for(int t:v)z+=t*t;return z;};return score(x)<score(y);});
  int words=(m.size()+63)/64; keep.assign(32,vector<vector<U>>(T+1,vector<U>(words)));
  for(int a=0;a<(int)m.size();a++){V v={};for(int i=1;i<32;i++)v[i]=v[i&(i-1)]+m[a][__builtin_ctz(i)];sums.push_back(v);
   for(int j=0;j<32;j++)for(int t=v[j];t<=T;t++)keep[j][t][a/64]|=1ull<<(a%64);
  }
 }
};
struct Rect{
 int n[32][32]={};
 Rect(unsigned s){for(int i=1;i<32;i++){int v=(s>>(5*__builtin_ctz(i)))&31;for(int j=1;j<32;j++)n[i][j]=n[i&(i-1)][j]+__builtin_popcount(v&j);}}
};
bool cover(const Rect&r,const F& f,const Bank& A,const Bank& B){
 int T=A.T,W=(B.m.size()+63)/64;vector<U> bits(W);
 for(auto &v:A.sums){
  bool ok=true;for(int i=1;i<32;i++)if(v[i]>f[r.n[i][31]]){ok=false;break;}if(!ok)continue;
  fill(bits.begin(),bits.end(),~0ull);
  for(int j=1;j<31;j++){
   int u=T;
   for(int i=1;i<32;i++)u=min(u,T-v[i]+f[r.n[i][j]]);
   if(u<0){ok=false;break;}
   U any=0;for(int t=0;t<W;t++){bits[t]&=B.keep[j][u][t];any|=bits[t];}
   if(!any){ok=false;break;}
  }
  if(ok)return true;
 }
 return false;
}
int main(){
 auto oo=orbits(); Bank A(8),B(16);
 printf("support orbits %zu; half-residue margins %zu\n",oo.size(),A.m.size());
 vector<array<int,4>> hist;vector<F> fs;
 for(int n0=0;n0<=18;n0++)for(int n1=0;n0+n1<=18;n1++)for(int n2=0;n0+n1+n2<=18;n2++){
  int n3=18-n0-n1-n2;if(n1+2*n2+3*n3!=33)continue;
  hist.push_back({n0,n1,n2,n3});F f={};int id=0;
  for(int a=0;a<4;a++)for(int t=0;t<hist.back()[a];t++){f[id+1]=f[id]+2*a+1;id++;}
  fs.push_back(f);
 }
 vector<int> count(hist.size());int uniform[11]={};
 for(auto o:oo){
  Rect r(o.s);
  for(int h=0;h<(int)fs.size();h++)if(cover(r,fs[h],A,A))count[h]+=o.n;
  for(int lo=1;lo<=10;lo++){
   F f;for(int j=0;j<=18;j++)f[j]=max(lo*j,186-15*(18-j));
   if(cover(r,f,B,B))uniform[lo]+=o.n;
  }
 }
 for(int i=0;i<(int)hist.size();i++)printf("B histogram %d,%d,%d,%d: %d / 480700 lift supports\n",hist[i][0],hist[i][1],hist[i][2],hist[i][3],count[i]);
 for(int j=1;j<=10;j++)printf("untwisted min-cap >=%d: %d / 480700\n",j,uniform[j]);
}
'''
(w/"a.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17",str(w/"a.cpp"),"-o",str(w/"a")],check=True)
subprocess.run([str(w/"a")],check=True,timeout=265)
```
