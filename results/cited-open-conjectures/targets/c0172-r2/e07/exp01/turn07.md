```python
from pathlib import Path
import tempfile, subprocess, shutil

td = Path(tempfile.mkdtemp(prefix="branchmask_"))
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
using namespace std;
using U=uint32_t;
using Rel=array<vector<U>,51>;
int col[1024][5], wi[1024], rep[51], tr[1024][16], from[1024][16];
int O[]={0,1,2,3,4},L[]={0,1,2,6,5},R[]={0,5,6,3,4},H[]={2,3,6};
int adj[7]={};
const U top=(1u<<20)-1;
int pc(U x){return __builtin_popcount(x);}
int sat(int m){return pc(m)>=3?15:m;}
struct Q{int o,l,r;U base[2];bool rain;};
vector<Q> qs;
void init(){
 int n=0;
 for(int k=0;k<1024;k++){
  int x=k,first[4]={-1,-1,-1,-1},z=0,a=0;
  for(int j=4;j>=0;j--){col[k][j]=x%4;x/=4;}
  for(int c:col[k]){if(first[c]<0)first[c]=a++;z=4*z+first[c];}
  for(int &v:first)if(v<0)v=a++;
  for(int m=0;m<16;m++)for(int c=0;c<4;c++)
    if(m>>c&1)from[k][m]|=1<<first[c];
  for(int m=0;m<16;m++)tr[k][from[k][m]]=m;
  if(z==k){rep[n]=k;wi[k]=n++;}else wi[k]=wi[z];
 }
 if(n!=51)abort();
 auto cycle=[](int *p,int n){for(int i=0;i<n;i++){
  int u=p[i],v=p[(i+1)%n];adj[u]|=1<<v;adj[v]|=1<<u;
 }};
 cycle(O,5);cycle(L,5);cycle(R,5);cycle(H,3);
 for(int i=0;i<51;i++)for(int x=0;x<4;x++)for(int y=0;y<4;y++){
  int c[7];copy(col[rep[i]],col[rep[i]]+5,c);c[5]=x;c[6]=y;
  auto word=[&](int *p){int j=0;for(int a=0;a<5;a++)j=4*j+c[p[a]];return j;};
  Q q{i,word(L),word(R),{0,0},pc((1<<c[2])|(1<<c[3])|(1<<y))==3};
  for(int v=0;v<7;v++){
   int m=0;for(int j=0;j<7;j++)if(adj[v]>>j&1)m|=1<<c[j];
   q.base[0]|=U(sat(m))<<(4*v);
  }
  q.base[1]=q.base[0];for(int v:H)q.base[1]|=15u<<(4*v);
  qs.push_back(q);
 }
}
void put(vector<U>&z,U s){
 for(U p:z)if((s&p)==s)return;
 z.erase(remove_if(z.begin(),z.end(),[&](U p){return (s&p)==p;}),z.end());
 z.push_back(s);
}
bool covers(const Rel&a,const Rel&b){
 for(int i=0;i<51;i++)for(U s:b[i]){
  bool ok=false;for(U p:a[i])if((p&s)==s){ok=true;break;}
  if(!ok)return false;
 }
 return true;
}
Rel cap(int M){
 Rel B;
 for(int i=0;i<51;i++)for(int h=0;h<4;h++){
  int *c=col[rep[i]],m[5],hm=0;bool ok=true;
  for(int j=0;j<5;j++){hm|=1<<c[j];m[j]=(1<<c[(j+4)%5])|(1<<h)|(1<<c[(j+1)%5]);}
  for(int j=0;j<5;j++)if(M>>j&1){
   int k=(j+1)%5,tm=(1<<h)|(1<<c[j])|(1<<c[k]);
   if(pc(tm)!=3){ok=false;break;}hm=m[j]=m[k]=15;
  }
  if(ok && pc(hm)>=3){U s=0;for(int j=0;j<5;j++)s|=U(sat(m[j]))<<(4*j);put(B[i],s);}
 }
 return B;
}
Rel orient(const Rel&a,int k,int d){
 Rel b;
 for(int i=0;i<51;i++){
  int w=0;for(int j=0;j<5;j++)w=4*w+col[rep[i]][(k+5+d*j)%5];
  for(U s:a[i]){
   U p=0;for(int j=0;j<5;j++)p|=U(from[w][(s>>(4*((k+5+d*j)%5)))&15])<<(4*j);
   b[wi[w]].push_back(p);
  }
 }
 return b;
}
struct Child{
 vector<U> l[1024],r[1024];
 Child(const Rel&a){
  for(int k=0;k<1024;k++)for(U s:a[wi[k]]){
   U u=0,v=0;
   for(int j=0;j<5;j++){
    U z=tr[k][(s>>(4*j))&15];u|=z<<(4*L[j]);v|=z<<(4*R[j]);
   }
   l[k].push_back(u);r[k].push_back(v);
  }
 }
};
Rel join(const Child&a,const Child&b,int g){
 Rel out;
 for(const Q&q:qs){
  auto &z=out[q.o];if((g&&!q.rain) || (z.size()==1 && z[0]==top))continue;
  for(U l:a.l[q.l]){
   U p=l|q.base[g];
   for(U r:b.r[q.r]){
    U t=p|r;
    if(pc((t>>20)&15)<3 || pc((t>>24)&15)<3)continue;
    U s=0;for(int i=0;i<5;i++)s|=U(sat((t>>(4*i))&15))<<(4*i);
    put(z,s);if(s==top)break;
   }
   if(z.size()==1 && z[0]==top)break;
  }
 }
 return out;
}
vector<Rel> live;
bool insert(const Rel&a,bool orbit){
 for(const Rel&f:live)if(covers(a,f))return false;
 for(int k=0;k<(orbit?5:1);k++)for(int j=0;j<(orbit?2:1);j++){
  Rel b=orient(a,k,j?-1:1);
  bool found=false;for(const Rel&f:live)if(covers(b,f)){found=true;break;}
  if(found)continue;
  live.erase(remove_if(live.begin(),live.end(),[&](const Rel&f){return covers(f,b);}),live.end());
  live.push_back(move(b));
 }
 return true;
}
int main(){
 init();
 for(int m=0;m<32;m++)insert(cap(m),false);
 printf("exact cap antichain %zu\n",live.size());fflush(stdout);
 auto start=chrono::steady_clock::now();
 for(int depth=1;depth<=8;depth++){
  vector<Rel> last=live;vector<Child> children;children.reserve(last.size());
  for(const Rel&a:last)children.emplace_back(a);
  int changed=0,ct=0,mins[]={52,52},contained[]={0,0};
  for(const Child&a:children)for(const Child&b:children)for(int g=0;g<2;g++){
   Rel h=join(a,b,g);int fw=0;
   for(const auto&v:h)fw+=find(v.begin(),v.end(),top)!=v.end();
   mins[g]=min(mins[g],fw);ct++;
   bool old=false;for(const Rel&f:last)if(covers(h,f)){old=true;break;}contained[g]+=old;
   changed+=insert(h,true);
   if(ct%1000==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>150){
    printf("partial depth %d tested %d / %zu live %zu input-contained %d %d min-finished %d %d\n",
      depth,ct,2*children.size()*children.size(),live.size(),contained[0],contained[1],mins[0],mins[1]);
    return 0;
   }
  }
  printf("depth %d tested %d live %zu new orbits %d input-contained %d %d min-finished %d %d\n",
   depth,ct,live.size(),changed,contained[0],contained[1],mins[0],mins[1]);fflush(stdout);
  if(!changed)break;
 }
}
'''
(td/"exact.cpp").write_text(src)
subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17",str(td/"exact.cpp"),"-o",str(td/"exact")],check=True)
print("exact transfer source",td,"previous run files accessible",
      (Path("/tmp/pentajoin_z3swoqrg")/"T.bin").is_file(),flush=True)
subprocess.run([str(td/"exact")],check=True)
```
