```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess, time

# Classify the punctured kernels directly. Marking h in an eleven-coordinate
# sum-zero code and deleting it is bijective with a five-space in F_3^10;
# the inverse appends minus the sum. Thus S_10 is exactly the right symmetry.
work = Path(mkdtemp(prefix="egz-puncture-"))
print("workspace:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <numeric>
#include <vector>
using namespace std;
using A5=array<int,5>;
int C[90][6],pw[]={1,3,9,27,81,243},fact[]={1,1,2,6,24,120,720,5040,40320,362880,3628800};
int dig[243][5],addt[243][243],negv[243],delv[5][243],per[24][81],crank[1<<20];
vector<int> cunpack;
vector<uint32_t> tab;
struct Parent{
 A5 f; int syn[9],aut=0; unsigned char norm[243],orb[243];
};
vector<Parent>P(1);
int rk(const A5&s){
 int k=0;for(int j=0;j<5;j++)k+=C[(s[j]>>4)+j][j+1];return k;
}
int pack(const A5&s){
 int k=0;for(int j=0;j<5;j++)k|=(s[j]&15)<<(4*j);return k;
}
int root(int* uf,int x){while(uf[x]!=x){uf[x]=uf[uf[x]];x=uf[x];}return x;}
void autmap(int*uf,const A5&basis){
 int t[243]={};for(int j=0;j<5;j++)for(int x=0;x<pw[j];x++){
  t[x+pw[j]]=addt[t[x]][basis[j]]; t[x+2*pw[j]]=addt[t[x+pw[j]]][basis[j]];
 }
 for(int x=0;x<243;x++){int a=root(uf,x),b=root(uf,t[x]);uf[max(a,b)]=min(a,b);}
}
void makeparent(const A5&f,int key){
 const int id=P.size(); assert(id<(1<<18));
 Parent pa{};pa.f=f;int cols[9],uf[243];iota(uf,uf+243,0);
 for(int j=0;j<4;j++){cols[j]=pw[j];int x=0;for(int i=0;i<5;i++)x+=dig[f[i]][j]*pw[i];pa.syn[j]=negv[x];}
 for(int j=0;j<5;j++){cols[4+j]=f[j];pa.syn[4+j]=pw[j];}
 int ties=1;
 for(int j=0;j<5;){int l=j+1;while(l<5&&f[l]==f[j])l++;ties*=fact[l-j];
  for(int i=j+1;i<l;i++){A5 a={1,3,9,27,81};swap(a[j],a[i]);autmap(uf,a);}j=l;}
 for(int mask=0;mask<512;mask++)if(__builtin_popcount((unsigned)mask)==4){
  int b[4],co[5],nb=0,nc=0;
  for(int j=0;j<9;j++)if(mask>>j&1)b[nb++]=cols[j];else co[nc++]=j;
  int coords[81],images[81]={};fill(coords,coords+81,-1);coords[0]=0;
  bool indep=true;
  for(int j=0;j<4;j++){
   if(coords[b[j]]>=0){indep=false;break;}
   for(int x=0;x<pw[j];x++){
    int y=images[x+pw[j]]=addt[images[x]][b[j]];
    int z=images[x+2*pw[j]]=addt[y][b[j]];
    coords[y]=x+pw[j];coords[z]=x+2*pw[j];
   }
  }
  if(!indep)continue;
  int fc[5];for(int j=0;j<5;j++)fc[j]=coords[cols[co[j]]];
  for(int pi=0;pi<24;pi++){
   A5 s;for(int j=0;j<5;j++)s[j]=16*per[pi][fc[j]]+co[j];
   sort(s.begin(),s.end());int k=rk(s);
   if(!tab[k])tab[k]=(uint32_t(id)<<14)|crank[pack(s)];
   else assert(int(tab[k]>>14)==id);
   if(k==key){
    pa.aut+=ties;A5 a;bool ident=true;
    for(int j=0;j<5;j++){a[j]=pa.syn[s[j]&15];ident&=a[j]==pw[j];}
    if(!ident)autmap(uf,a);
   }
  }
 }
 for(int x=0;x<243;x++){pa.norm[x]=root(uf,x);pa.orb[pa.norm[x]]++;}
 assert(pa.aut && fact[9]%pa.aut==0);P.push_back(pa);
}
int main(){
 C[0][0]=1;for(int i=1;i<90;i++){C[i][0]=1;for(int j=1;j<=5;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 for(int x=0;x<243;x++)for(int j=0;j<5;j++)dig[x][j]=x/pw[j]%3;
 for(int x=0;x<243;x++){
  for(int j=0;j<5;j++){negv[x]+=(3-dig[x][j])%3*pw[j];delv[j][x]=x%pw[j]+(x/pw[j+1])*pw[j];}
  for(int y=0;y<243;y++)for(int j=0;j<5;j++)addt[x][y]+=(dig[x][j]+dig[y][j])%3*pw[j];
 }
 array<int,4> p={0,1,2,3};int pi=0;
 do{for(int x=0;x<81;x++)for(int j=0;j<4;j++)per[pi][x]+=dig[x][p[j]]*pw[j];pi++;}while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<(1<<20);i++){int used=0;bool ok=true;for(int j=0;j<5;j++){
  int v=(i>>(4*j))&15;if(v>=9||(used>>v&1)){ok=false;break;}used|=1<<v;}
  if(ok){crank[i]=cunpack.size();cunpack.push_back(i);}}
 assert(cunpack.size()==15120);
 tab.resize(C[85][5]);int key=0;
 for(int e=0;e<81;e++)for(int d=0;d<=e;d++)for(int c=0;c<=d;c++)for(int b=0;b<=c;b++)for(int a=0;a<=b;a++,key++)
  if(!tab[key])makeparent({a,b,c,d,e},key);
 assert(key==int(tab.size()));
 uint64_t mass9=0;for(size_t i=1;i<P.size();i++)mass9+=fact[9]/P[i].aut;
 printf("length-nine parents: %zu, labeled mass: %llu\n",P.size()-1,(unsigned long long)mass9);fflush(stdout);
 vector<unsigned char>seen(P.size()*243);
 ofstream out("kernels.bin",ios::binary);
 uint64_t mass10=0;int nk=0,nrooted=0;
 for(int id=1;id<int(P.size());id++)for(int v=0;v<243;v++){
  const auto&pa=P[id];if(pa.norm[v]!=v)continue;nrooted++;
  int first=id*243+v;if(seen[first])continue;
  int cols[10];for(int j=0;j<5;j++){cols[j]=pw[j];cols[j+5]=pa.f[j]+81*dig[v][j];}
  int same=0;
  for(int h=0;h<10;h++){
   int u=cols[h];if(!u)continue;
   int t=0;while(!dig[u][t])t++;int du=delv[t][u],a=dig[u][t];
   A5 s;int vals[5];
   for(int j=0;j<5;j++){
    int x=(h==j+5?pw[t]:cols[5+j]);int z=dig[x][t]*a%3;vals[j]=z;
    int f=addt[delv[t][x]][z==0?0:z==1?negv[du]:du];s[j]=16*f+j;
   }
   sort(s.begin(),s.end());uint32_t k=tab[rk(s)];assert(k);
   int id2=k>>14,co=cunpack[k&16383],w=0;const auto&pb=P[id2];
   for(int j=0;j<5;j++){
    int z=vals[s[j]&15],y=pb.syn[(co>>(4*j))&15];
    w=addt[w][z==0?0:z==1?y:negv[y]];
   }
   int addr=id2*243+pb.norm[w];seen[addr]=1;same+=(addr==first);
  }
  assert(same && pa.aut%pa.orb[v]==0);
  int aut=same*(pa.aut/pa.orb[v]);assert(fact[10]%aut==0);
  mass10+=fact[10]/aut;nk++;
  for(int j=5;j<10;j++)out.put(char(cols[j]));out.write((char*)&aut,4);
 }
 out.close();
 printf("punctured S10 classes: %d; rooted active types: %d; labeled mass: %llu\n",nk,nrooted,(unsigned long long)mass10);
 assert(mass10==1506472167928ULL);
}
'''
(work/"classify.cpp").write_text(src)
t=time.monotonic()
subprocess.run(["g++","-O3","-std=c++17","classify.cpp","-o","classify"],cwd=work,check=True)
subprocess.run(["./classify"],cwd=work,check=True)
print("class table bytes:", (work/"kernels.bin").stat().st_size,
      "seconds:", round(time.monotonic()-t,1), flush=True)
```
