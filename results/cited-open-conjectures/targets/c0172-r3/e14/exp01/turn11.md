```python
import subprocess, tempfile
from pathlib import Path
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <deque>
#include <vector>
#include <chrono>
using namespace std;
using B=__uint128_t;using R=array<B,4>;using K=array<R,27>;using M=array<R,400>;
int ix[4][4][16][16],u[400],r[400],a[400],b[400],g[5][400],pp[24][400],rep[27],ow[400],pm[400],nr;
M D,leaf[5];
int sat(int m){return __builtin_popcount(m)>=3?15:m;}
B bit(int i){return B(1)<<(i%100);}
int take(B&z){unsigned long long l=z;int t=l?__builtin_ctzll(l):64+__builtin_ctzll((unsigned long long)(z>>64));z&=z-1;return t;}
void init(){
 int n=0;
 for(int h=0;h<4;h++)for(int s=0;s<4;s++)for(int v=0;v<16;v++)if(sat(v)==v&&(v>>s&1))for(int w=0;w<16;w++)if(sat(w)==w&&(w>>h&1)){ix[h][s][v][w]=n;u[n]=h;r[n]=s;a[n]=v;b[n++]=w;}
 for(int i=0;i<n;i++){for(int h=0;h<5;h++)g[h][i]=ix[u[i]][r[i]][sat(a[i]|(h==4?0:1<<h))][b[i]];
 for(int j=0;j<n;j++)if(u[i]==u[j]&&r[i]==r[j]&&!(a[j]&~a[i])&&!(b[j]&~b[i]))D[i][u[j]]|=bit(j);}
 array<int,4> p={0,1,2,3};int z=0;
 do{int m[16]={};for(int t=0;t<16;t++)for(int j=0;j<4;j++)if(t>>j&1)m[t]|=1<<p[j];
 for(int i=0;i<n;i++)pp[z][i]=ix[p[u[i]]][p[r[i]]][m[a[i]]][m[b[i]]];z++;}while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<n;i++){bool f=true;for(auto&p:pp)if(p[i]<i)f=false;if(f){rep[nr]=i;for(int t=0;t<24;t++){ow[pp[t][i]]=nr;pm[pp[t][i]]=t;}nr++;}}
 if(n!=400||nr!=27)__builtin_trap();
}
M pre(bool c,const M&t){M m={};for(int i=0;i<400;i++)for(int v=0;v<4;v++){int j;
 if(c){if(sat(a[i]|1<<v)!=15)continue;j=ix[v][r[i]][1<<u[i]|1<<r[i]][sat(b[i]|1<<v)];}
 else{if(sat(b[i]|1<<v)!=15)continue;j=ix[u[i]][v][sat(a[i]|1<<v)][1<<u[i]|1<<r[i]];}
 for(int h=0;h<4;h++)m[i][h]|=t[j][h];}return m;}
K key(const M&t){K k;for(int i=0;i<27;i++)k[i]=t[rep[i]];return k;}
M lift(const K&k){M m={};for(int i=0;i<400;i++)for(int h=0;h<4;h++){B z=k[ow[i]][h];while(z){int j=pp[pm[i]][100*h+take(z)];m[i][u[j]]|=bit(j);}}return m;}
bool sub(const K&x,const K&y){for(int i=0;i<27;i++)for(int h=0;h<4;h++)if(x[i][h]&~y[i][h])return false;return true;}
struct T{K z;M m;int k;};deque<T> ls;using G=array<vector<int>,5>;G E,P,H,N;deque<int> work;
bool has(const vector<int>&v,const K&t){for(int j:v)if(sub(ls[j].z,t))return true;return false;}
int add(G&f,int k,const K&z){auto&v=f[k];if(has(v,z))return -1;
 v.erase(remove_if(v.begin(),v.end(),[&](int j){return sub(z,ls[j].z);}),v.end());v.push_back(ls.size());work.push_back(ls.size());ls.push_back({z,lift(z),k});return ls.size()-1;}
bool live(const G&f,int j){auto&v=f[ls[j].k];return find(v.begin(),v.end(),j)!=v.end();}
B post(B z,int h,int f){B v=0;while(z)v|=D[g[f][100*h+take(z)]][h];return v;}
B prod(B z,int h,const M&m,int v,int j,int k){B out=0;while(z)out|=m[g[j][g[k][100*h+take(z)]]][v];return out;}
K join(const M&l,const M&m,int mode){
 K z={};for(int e=0;e<27;e++){int i=rep[e],s=u[i];for(int v=0;v<4;v++)for(int p=0;p<4;p++){
  if(mode==-1){z[e][v]|=prod(l[i][p],p,m,v,4,4);}
  if(mode==0){z[e][v]|=post(prod(l[g[v][i]][p],p,m,v,4,4),v,s);}
  if(mode==1&&s!=v&&p!=s&&p!=v){for(int x=0;x<4;x++){
   B t=prod(l[g[v][g[x][i]]][p],p,m,v,x,4);z[e][v]|=post(post(t,v,x),v,s);}}
  if(mode==2&&p!=s&&p!=v){for(int x=0;x<4;x++)if(x!=p&&x!=v)for(int y=0;y<4;y++)if(y!=p&&y!=s){
   B t=prod(l[g[x][i]][p],p,m,v,x,y);z[e][v]|=post(t,v,y);}}
  if(mode==3&&p!=s&&p!=v&&s!=v){for(int x=0;x<4;x++){
   B t=prod(l[g[x][i]][p],p,m,v,x,4);z[e][v]|=post(t,v,x);}}
 }}return z;
}
K chord(const M&m){
 K t={};for(int e=0;e<27;e++)for(int v=0;v<4;v++){int i=rep[e];t[e][v]=post(m[g[v][i]][v],v,u[i]);}return t;
}
vector<int> flat(const G&f){vector<int> v;for(auto&j:f)v.insert(v.end(),j.begin(),j.end());return v;}
void sizes(const char*n,const G&f){printf("%s",n);for(auto&v:f)printf(" %zu",v.size());puts("");fflush(stdout);}
int closing(const M&t,const M&f){
 int z=0;for(int i=0;i<400;i++)for(int v=0;v<4;v++){B b=t[i][v];while(b){int j=100*v+take(b);z+=bool(f[j][u[i]]&bit(i));}}return z;
}
int main(){init();M t=pre(true,D);for(int k=0;k<5;k++){leaf[k]=t;add(E,k,key(t));t=pre(false,t);}if(t!=leaf[4])__builtin_trap();
 while(!work.empty()){
  int i=work.front();work.pop_front();if(!live(E,i))continue;
  for(int j=0;j<=i;j++)if(live(E,j))for(int m=0;m<2;m++)for(int d=0;d<1+(j!=i);d++)
   add(E,min(4,ls[i].k+ls[j].k),join(ls[d?j:i].m,ls[d?i:j].m,m));
 }
 sizes("triangle initial E",E);
 for(int round=0;round<6;round++){
  auto es=flat(E);P={};H={};N={};work.clear();for(int j:es)add(P,ls[j].k,ls[j].z);
  while(!work.empty()){int i=work.front();work.pop_front();if(!live(P,i))continue;
   for(int j:es)add(P,min(4,ls[i].k+ls[j].k),join(ls[i].m,ls[j].m,-1));}
  for(int i:flat(P))for(int j:es)add(H,min(4,ls[i].k+ls[j].k),join(ls[i].m,ls[j].m,-1));
  sizes("nonempty paths",P);sizes("paths of length >=2",H);
  // A corner gadget is a *path* substitute, not a child with an actual chord.
  // Choose the shared endpoint away from the root edge; its two neighboring
  // child sides exist. Examine whether treating this compressed corner as one
  // member of P suffices for arbitrary lengths, on either side of the corner.
  for(int mode=2;mode<=3;mode++){
   long miss=0,all=0;
   for(int i:es)for(int j:es){
    int k=min(4,ls[i].k+ls[j].k);K z=join(ls[i].m,ls[j].m,mode);
    if(!has(P[k],z)){if(miss<3)printf("corner miss mode %d progress %d %d ids %d %d\n",mode,ls[i].k,ls[j].k,i,j);miss++;}all++;
   }printf("mode %d corner P inclusions %ld/%ld\n",mode,all-miss,all);
  }
  for(int i:flat(H))add(N,ls[i].k,chord(ls[i].m));
  for(int i:es)for(int j:es)add(N,min(4,ls[i].k+ls[j].k),join(ls[i].m,ls[j].m,1));
  long nr=0;int lo=999999,fail=0;
  for(int j:flat(N))for(int l=0;l<=4;l++)if(l+ls[j].k>=4){
   int v=closing(ls[j].m,leaf[l]);nr++;lo=min(lo,v);fail+=!v;}
  printf("nonleaf root checks %ld min=%d failed=%d\n",nr,lo,fail);
  int changes=0;for(int j:flat(N))changes+=add(E,ls[j].k,ls[j].z)>=0;
  sizes("E after chorded general paths and triangle hubs",E);
  printf("round %d changes %d\n",round,changes);fflush(stdout);
  if(!changes||fail)break;
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'q.cpp';p.write_text(src)
    subprocess.run(['g++','-O3','-march=native','-std=c++17',str(p),'-o',d+'/q'],check=True)
    subprocess.run([d+'/q'],check=True,timeout=277)
```
