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
M D;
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
struct T{K z;M m;int k;bool live;};deque<T> ls;using Group=array<vector<int>,5>;Group E,P,H;deque<int> work;
bool has(const vector<int>&v,const K&t){for(int j:v)if(sub(ls[j].z,t))return true;return false;}
int add(Group&G,int k,const K&z){auto&v=G[k];if(has(v,z))return -1;
 v.erase(remove_if(v.begin(),v.end(),[&](int j){if(!sub(z,ls[j].z))return false;ls[j].live=false;return true;}),v.end());
 v.push_back(ls.size());work.push_back(ls.size());ls.push_back({z,lift(z),k,true});return ls.size()-1;}
B post(B z,int h,int f,int j){B v=0;while(z)v|=D[g[j][g[f][100*h+take(z)]]][h];return v;}
B prod(B z,int h,const M&m,int v,int j,int k){B out=0;while(z)out|=m[g[j][g[k][100*h+take(z)]]][v];return out;}
K join(const M&l,const M&m,int mode){
 K z={};for(int e=0;e<27;e++){int i=rep[e],s=u[i];for(int v=0;v<4;v++)for(int p=0;p<4;p++){
  if(mode==-1){z[e][v]|=prod(l[i][p],p,m,v,4,4);}
  if(mode==0){B t=prod(l[g[v][i]][p],p,m,v,4,4);z[e][v]|=post(t,v,s,4);}
  if(mode==1&&s!=v&&p!=s&&p!=v){for(int x=0;x<4;x++){
   B t=prod(l[g[v][g[x][i]]][p],p,m,v,x,4);z[e][v]|=post(t,v,s,x);}}
  // x serves the arc v--s--...--p; y serves p--...--v.
  // Ignore interior spokes on both arcs.  Count both hubs at p and v,
  // count the partner at each hub, and do not supply a virtual pv chord.
  if(mode==2&&p!=v){for(int x=0;x<4;x++)if(x!=p&&x!=v)for(int y=0;y<4;y++)if(sat(1<<s|1<<p|1<<v|1<<y)==15){
   B t=prod(l[g[v][g[x][i]]][p],p,m,v,x,y);B h=post(t,v,s,x);z[e][v]|=post(h,v,y,4);}}
  // p--...--s--v is now the second arc, p and s are common
  // endpoints: y serves s..p; x serves p..v--s.
  if(mode==3&&s!=p){for(int x=0;x<4;x++)if(x!=p&&x!=s)for(int y=0;y<4;y++)if(sat(1<<s|1<<p|1<<v|1<<y)==15){
   B t=prod(l[g[y][g[v][g[x][i]]]][p],p,m,v,x,y);z[e][v]|=post(t,v,s,x);}}
 }}return z;
}
vector<int> flat(const Group&G){vector<int> v;for(auto&f:G)v.insert(v.end(),f.begin(),f.end());return v;}
void sizes(const char*name,const Group&G){printf("%s",name);for(auto&v:G)printf(" %zu",v.size());puts("");fflush(stdout);}
int main(){init();M t=pre(true,D);for(int k=0;k<5;k++){add(E,k,key(t));t=pre(false,t);}
 auto start=chrono::steady_clock::now();auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
 while(!work.empty()){
  int i=work.front();work.pop_front();if(!ls[i].live)continue;
  for(int j=0;j<=i;j++)if(ls[j].live)for(int m=0;m<2;m++)for(int d=0;d<1+(j!=i);d++)
   add(E,min(4,ls[i].k+ls[j].k),join(ls[d?j:i].m,ls[d?i:j].m,m));
 }
 sizes("ordinary + centered triangles",E);auto es=flat(E);
 for(int j:es)add(P,ls[j].k,ls[j].z);
 long long n=0;
 while(!work.empty()){
  int i=work.front();work.pop_front();if(!ls[i].live)continue;
  for(int j:es){add(P,min(4,ls[i].k+ls[j].k),join(ls[i].m,ls[j].m,-1));n++;}
 }
 sizes("nonempty path minima over arbitrary child tables",P);
 printf("path checks %lld elapsed %.1f\n",n,sec());fflush(stdout);
 auto ps=flat(P);
 for(int i:ps)for(int j:es)add(H,min(4,ls[i].k+ls[j].k),join(ls[i].m,ls[j].m,-1));
 sizes("paths of length at least two",H);auto hs=flat(H);
 for(int mode=1;mode<=3;mode++){
 long hit=0,miss=0;int types[5]={};
 for(int i:(mode==3?hs:es))for(int j:(mode==3?es:hs)){
   K t=join(ls[i].m,ls[j].m,mode);int k=min(4,ls[i].k+ls[j].k);
   if(has(E[k],t))hit++;else{miss++;types[k]++;if(miss<3)printf("mode %d miss ids %d %d\n",mode,i,j);}
 }
 printf("mode %d: %ld hit %ld miss (by progress",mode,hit,miss);for(int v:types)printf(" %d",v);printf("); elapsed %.1f\n",sec());fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'q.cpp';p.write_text(src)
    subprocess.run(['g++','-O3','-march=native','-std=c++17',str(p),'-o',d+'/q'],check=True)
    subprocess.run([d+'/q'],check=True,timeout=275)
```
