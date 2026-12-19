```python
import tempfile,subprocess
from pathlib import Path
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <deque>
#include <vector>
#include <chrono>
using namespace std;
using B=__uint128_t;using Row=array<B,4>;using K=array<Row,27>;using M=array<Row,400>;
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
bool sub(const K&x,const K&y){for(int i=0;i<27;i++)for(int h=0;h<4;h++)if(x[i][h]&~y[i][h])return false;return true;}
struct T{K z;M m;int c,k;bool live;};deque<T> ls;vector<int> groups[3][5],E[5],H[5];deque<int> work;
bool has(const vector<int>&v,const K&t){for(int j:v)if(sub(ls[j].z,t))return true;return false;}
void add(const M&m,int c,int k){K z=key(m);auto&v=groups[c][k];if(has(v,z))return;
 v.erase(remove_if(v.begin(),v.end(),[&](int j){if(!sub(z,ls[j].z))return false;ls[j].live=false;return true;}),v.end());
 v.push_back(ls.size());work.push_back(ls.size());ls.push_back({z,m,c,k,true});}
B post(B z,int h,int f,int j){B v=0;while(z)v|=D[g[j][g[f][100*h+take(z)]]][h];return v;}
B prod(B z,int h,const M&m,int v,int j,int k){B out=0;while(z)out|=m[g[j][g[k][100*h+take(z)]]][v];return out;}
// Traversal s--p--v; root edge v--s is real. In mode 2 p,v are
// common endpoints; x serves v,s,p and y serves the entire p--v arc.
K cell(const M&l,const M&m,int mode){
 K z={};for(int e=0;e<27;e++){int i=rep[e],s=u[i];for(int v=0;v<4;v++)for(int p=0;p<4;p++){
  if(mode==0){B t=prod(l[g[v][i]][p],p,m,v,4,4);z[e][v]|=post(t,v,s,4);}
  if(mode==1&&s!=v&&p!=s&&p!=v){for(int x=0;x<4;x++){
   B t=prod(l[g[v][g[x][i]]][p],p,m,v,x,4);z[e][v]|=post(t,v,s,x);}}
  if(mode==2&&p!=v){for(int x=0;x<4;x++)if(x!=p&&x!=v)for(int y=0;y<4;y++)if(sat(1<<s|1<<p|1<<v|1<<y)==15){
   B t=prod(l[g[v][g[x][i]]][p],p,m,v,x,y);B h=post(t,v,s,x);z[e][v]|=post(h,v,y,4);}}
 }}return z;
}
int main(){init();add(pre(true,D),1,0);while(!work.empty()){
 int i=work.front();work.pop_front();auto&t=ls[i];if(!t.live)continue;
 add(pre(true,t.m),2,t.k);add(pre(false,t.m),t.c,min(4,t.k+1));}
 for(int k=0;k<5;k++){H[k]=groups[2][k];E[k]=H[k];for(int j:groups[1][k]){
 if(!has(E[k],ls[j].z)){auto&v=E[k];v.erase(remove_if(v.begin(),v.end(),[&](int t){return sub(ls[j].z,ls[t].z);}),v.end());v.push_back(j);}}
 printf("progress %d; E %zu H %zu\n",k,E[k].size(),H[k].size());}
 for(int mode=0;mode<3;mode++){
 long yes=0,no=0,weak=0;for(int k=0;k<5;k++)for(int t=0;t<5;t++)for(int i:E[k])for(int j:(mode==2?H[t]:E[t])){
 auto z=cell(ls[i].m,ls[j].m,mode);int p=min(4,k+t);
 if(has(H[p],z))yes++;else{no++;weak+=has(E[p],z);if(no<=4)printf("miss mode=%d progress=%d,%d id=%d,%d\n",mode,k,t,i,j);}
 }
 printf("mode %d H-hits %ld misses %ld of which E-hits %ld\n",mode,yes,no,weak);fflush(stdout);}
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'q.cpp';p.write_text(src)
    subprocess.run(['g++','-O3','-march=native','-std=c++17',str(p),'-o',d+'/q'],check=True)
    subprocess.run([d+'/q'],timeout=275,check=True)
```
