```python
import tempfile, pathlib, shutil, subprocess
p = pathlib.Path(tempfile.mkdtemp(prefix="two8-"))
print("workspace", p, flush=True)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler"
(p/"base.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <queue>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Byte=uint8_t;
using Short=uint16_t;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lb(int x){return __builtin_ctz((unsigned)x);}
int row(U a,int i){return (a>>(8*i))&255;}
int col(U a,int j){int x=0;for(int i=0;i<8;i++)x|=((a>>(8*i+j))&1)<<i;return x;}
U rs(U a,int i){U x=((a>>(8*i))^(a>>(8*i+8)))&255;return a^(x<<(8*i))^(x<<(8*i+8));}
U cs(U a,int i){U x=((a>>i)^(a>>(i+1)))&0x0101010101010101ull;return a^(x<<i)^(x<<(i+1));}
U gen(U a,int k){switch(k){
case 0:return cs(rs(a,0),4);case 1:return rs(a,2);case 2:return cs(a,6);
case 3:return cs(rs(a,4),0);case 4:return rs(a,6);default:return cs(a,2);}}
struct Rep{U a;U w;};
template<class T> void save(const char*file,const vector<T>&v){ofstream f(file,ios::binary);f.write((const char*)v.data(),v.size()*sizeof(T));assert(f);}
template<class T> vector<T> load(const char*file){ifstream f(file,ios::binary|ios::ate);assert(f);size_t n=f.tellg();assert(n%sizeof(T)==0);vector<T>v(n/sizeof(T));f.seekg(0);f.read((char*)v.data(),n);assert(f);return v;}
struct Edge{int u,v,I,J;};
vector<Edge> edges(U a){vector<Edge>e;for(int u=4;u<8;u++)for(int v=0;v<4;v++)if(row(a,u)>>v&1)e.push_back({u,v,row(a,u)^(1<<v),col(a,v)^(1<<u)});assert(e.size()==6);return e;}
// A rectangle (I,J) in the reverse matrix must have matching number <=2.
vector<int> rects(U a,Edge e){vector<int>r;
 int opt=255^e.J^(1<<e.u);
 for(int t=opt;;t=(t-1)&opt){
  int T=t|(1<<e.u),I=e.I;
  for(int x=t;x;x&=x-1)I|=row(a,lb(x));
  assert(!(I>>e.v&1));r.push_back((I<<8)|(255^T));
  if(!t)break;
 }return r;
}
''')
(p/"prep.cpp").write_text(r'''
#include "base.hpp"
int main(){
 vector<int> blocks[625];int pow5[]={1,5,25,125};
 for(int m=0;m<65536;m++){
  int code=0;bool ok=true;
  for(int i=0;i<4;i++){ok&=pc((m>>(4*i))&15)==2+(i>=2);
   int d=4;for(int j=0;j<4;j++)d-=(m>>(4*j+i))&1;
   code+=d*pow5[i];
  }if(ok)blocks[code].push_back(m);
 }
 vector<U>all;
 for(int h=0;h<65536;h++)if(pc(h)==6){
  int rc=0,cc=0;U fixed=0x2010;
  for(int i=0;i<4;i++){
   int z=(h>>(4*i))&15;rc+=pc(z)*pow5[i];fixed|=(U)z<<(32+8*i);
   for(int j=0;j<4;j++)cc+=((z>>j)&1)*pow5[j];
  }
  for(int t:blocks[cc]){U a=fixed;
   for(int i=0;i<4;i++)a|=U((t>>(4*i))&15)<<(8*i);
   for(int b:blocks[rc]){U m=a;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(b>>(4*j+i)&1)m|=U(1)<<(36+8*i+j);
    all.push_back(m);
   }
  }
 }
 assert(all.size()==3290976);save("all",all);
 vector<Rep> reps;unordered_set<U>seen;seen.reserve(all.size());long wn=0;
 for(U a:all)if(!seen.count(a)){
  U o[64]={a};for(int k=0;k<6;k++)for(int i=0;i<(1<<k);i++)o[i+(1<<k)]=gen(o[i],k);
  sort(o,o+64);int w=unique(o,o+64)-o;seen.insert(o,o+w);reps.push_back({a,(U)w});wn+=w;
 }
 assert(wn==(long)all.size());save("reps",reps);
 cout<<"orbit count "<<reps.size()<<" total weight "<<wn<<endl;

 // Exact empty-rectangle feasibility: a fresh 0-1 matrix with the
 // required margins, its two fixed light entries already subtracted.
 static bool zero[65536],can[65536];
 for(int I=0;I<256;I++)for(int J=0;J<256;J++){
  int id=256*I+J;
  if(((I&3)&(J>>4))!=0)continue;
  if(!I||!J){zero[id]=true;continue;}
  if(pc(I)>5||pc(J)>5)continue;
  int c[18][18]={};int total=0;
  for(int i=0;i<8;i++){
   c[16][i]=3+(i>=4)-(i<2);c[8+i][17]=3+(i<4)-(i==4||i==5);
   total+=c[16][i];
   for(int j=0;j<8;j++)if(!(i<4&&j>=4)&&!((I>>i&1)&&(J>>j&1)))c[i][8+j]=1;
  }
  int flow=0;
  for(;;){int par[18],q[18]={16},n=1;fill(par,par+18,-1);par[16]=16;
   for(int i=0;i<n&&par[17]<0;i++)for(int v=0;v<18;v++)if(c[q[i]][v]&&par[v]<0){par[v]=q[i];q[n++]=v;}
   if(par[17]<0)break;
   for(int v=17;v!=16;v=par[v]){c[par[v]][v]--;c[v][par[v]]++;}flow++;
  }zero[id]=flow==total;
 }
 for(int id=0;id<65536;id++){
  can[id]=zero[id];
  for(int t=id;t&&!can[id];t&=t-1){
   int a=id^(t&-t);can[id]|=zero[a];
   for(int z=a;z&&!can[id];z&=z-1)can[id]|=zero[a^(z&-z)];
  }
 }
 ofstream fo("can",ios::binary);fo.write((char*)can,sizeof(can));fo.close();
 long hist[7]={},rh[7]={},nr[17]={};vector<Rep>possible;
 for(auto [a,w]:reps){
  int s=0;for(auto e:edges(a)){
   int n=0;for(int z:rects(a,e))n+=can[z];s+=n>0;nr[n]+=w;
  }hist[s]+=w;rh[s]++;if(s==6)possible.push_back({a,w});
 }
 save("possible",possible);
 cout<<"individually cut-feasible forward arcs: s, labelled F, orbits\n";
 for(int i=0;i<=6;i++)cout<<i<<" "<<hist[i]<<" "<<rh[i]<<"\n";
 cout<<"number of feasible T per heavy edge:";for(int i=0;i<=16;i++)cout<<" "<<nr[i];cout<<endl;
}
''')
subprocess.run([cc,"-std=c++17","-O3","prep.cpp","-o","prep"],cwd=p,check=True)
subprocess.run(["./prep"],cwd=p,check=True,timeout=240)
```
