```python
import subprocess, tempfile
from pathlib import Path
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <vector>
using namespace std;
using B=__uint128_t; using Row=array<B,4>; using Mat=array<Row,400>; using Key=array<Row,27>;
using Pools=array<vector<int>,5>;
int ix[4][4][16][16],u[400],r[400],a[400],b[400],g[5][400],P[24][400],rep[27],ow[400],pm[400];
Mat D,leaf[5];
int sat(int m){return __builtin_popcount(m)>=3?15:m;}
B bit(int i){return B(1)<<(i%100);}
int take(B&z){unsigned long long l=z;int t=l?__builtin_ctzll(l):64+__builtin_ctzll((unsigned long long)(z>>64));z&=z-1;return t;}
void ck(bool t){if(!t)abort();}
void init(){
 int n=0,nr=0;
 for(int h=0;h<4;h++)for(int s=0;s<4;s++)for(int v=0;v<16;v++)if(sat(v)==v&&(v>>s&1))for(int w=0;w<16;w++)if(sat(w)==w&&(w>>h&1)){ix[h][s][v][w]=n;u[n]=h;r[n]=s;a[n]=v;b[n++]=w;}
 for(int i=0;i<n;i++){for(int h=0;h<5;h++)g[h][i]=ix[u[i]][r[i]][sat(a[i]|(h==4?0:1<<h))][b[i]];
 for(int j=0;j<n;j++)if(u[i]==u[j]&&r[i]==r[j]&&!(a[j]&~a[i])&&!(b[j]&~b[i]))D[i][u[j]]|=bit(j);}
 array<int,4> p={0,1,2,3};int z=0;
 do{int m[16]={};for(int t=0;t<16;t++)for(int j=0;j<4;j++)if(t>>j&1)m[t]|=1<<p[j];
 for(int i=0;i<n;i++)P[z][i]=ix[p[u[i]]][p[r[i]]][m[a[i]]][m[b[i]]];z++;}while(next_permutation(p.begin(),p.end()));
 for(int i=0;i<n;i++){bool f=true;for(auto&p:P)if(p[i]<i)f=false;if(f){rep[nr]=i;for(int t=0;t<24;t++){ow[P[t][i]]=nr;pm[P[t][i]]=t;}nr++;}}
 ck(n==400&&nr==27);
}
Mat pre(bool c,const Mat&t){Mat m={};for(int i=0;i<400;i++)for(int v=0;v<4;v++){int j;
 if(c){if(sat(a[i]|1<<v)!=15)continue;j=ix[v][r[i]][1<<u[i]|1<<r[i]][sat(b[i]|1<<v)];}
 else{if(sat(b[i]|1<<v)!=15)continue;j=ix[u[i]][v][sat(a[i]|1<<v)][1<<u[i]|1<<r[i]];}
 for(int h=0;h<4;h++)m[i][h]|=t[j][h];}return m;}
Key key(const Mat&t){Key k;for(int i=0;i<27;i++)k[i]=t[rep[i]];return k;}
Mat lift(const Key&k){Mat m={};for(int i=0;i<400;i++)for(int h=0;h<4;h++){B z=k[ow[i]][h];while(z){int j=P[pm[i]][100*h+take(z)];m[i][u[j]]|=bit(j);}}return m;}
bool sub(const Key&x,const Key&y){for(int i=0;i<27;i++)for(int h=0;h<4;h++)if(x[i][h]&~y[i][h])return false;return true;}
struct Tab{Key z;Mat m;int k;};deque<Tab> pool;Pools E,H;deque<int> work;
bool has(const vector<int>&v,const Key&t){for(int j:v)if(sub(pool[j].z,t))return true;return false;}
int add(Pools&f,int k,const Key&z){auto&v=f[k];if(has(v,z))return 0;
 v.erase(remove_if(v.begin(),v.end(),[&](int j){return sub(z,pool[j].z);}),v.end());v.push_back(pool.size());work.push_back(pool.size());pool.push_back({z,lift(z),k});return 1;}
bool live(const Pools&f,int j){auto&v=f[pool[j].k];return find(v.begin(),v.end(),j)!=v.end();}
B post(B z,int h,int f){B v=0;while(z)v|=D[g[f][100*h+take(z)]][h];return v;}
B prod(B z,int h,const Mat&m,int v,int j,int k){B out=0;while(z)out|=m[g[j][g[k][100*h+take(z)]]][v];return out;}
Key join(const Mat&l,const Mat&m,int mode){
 Key z={};for(int e=0;e<27;e++){int i=rep[e],s=u[i];for(int v=0;v<4;v++)for(int p=0;p<4;p++){
  if(mode==0)z[e][v]|=prod(l[i][p],p,m,v,4,4);
  if(mode==2&&p!=s&&p!=v){for(int x=0;x<4;x++)if(x!=p&&x!=v)for(int y=0;y<4;y++)if(y!=p&&y!=s){
   B t=prod(l[g[x][i]][p],p,m,v,x,y);z[e][v]|=post(t,v,y);}}
  if(mode==1&&p!=s&&p!=v&&s!=v){for(int x=0;x<4;x++){
   B t=prod(l[g[x][i]][p],p,m,v,x,4);z[e][v]|=post(t,v,x);}}
 }}return z;
}
Key seal(const Mat&m,bool shortarc){Key t={};for(int e=0;e<27;e++)for(int v=0;v<4;v++){
 int i=rep[e],s=u[i];if(!shortarc){t[e][v]=post(m[g[v][i]][v],v,s);continue;}
 if(v!=s)for(int x=0;x<4;x++)if(x!=s&&x!=v)for(int y=0;y<4;y++)if(y!=s&&y!=v){
  B z=m[g[y][g[x][g[v][i]]]][v];t[e][v]|=post(post(post(z,v,x),v,y),v,s);}
 }return t;}
vector<int> flat(const Pools&f){vector<int> v;for(auto&j:f)v.insert(v.end(),j.begin(),j.end());return v;}
void sizes(const Pools&f){for(auto&v:f)printf(" %zu",v.size());}
array<int,2> close(const Mat&t,const Mat&f){int pairs=0,diag=0;for(int i=0;i<400;i++){int cnt=0;for(int v=0;v<4;v++){B b=t[i][v];while(b){int j=100*v+take(b);cnt+=bool(f[j][u[i]]&bit(i));}}pairs+=cnt;diag+=!!cnt;}return {pairs,diag};}
int main(){init();Mat t=pre(true,D);for(int k=0;k<5;k++){leaf[k]=t;ck(lift(key(t))==t);add(E,k,key(t));t=pre(false,t);}ck(t==leaf[4]);
 int rd=0;for(;;){ck(++rd<=12);auto es=flat(E);H={};work.clear();
  for(int i:es)for(int j:es)for(int m=0;m<3;m++)add(H,min(4,pool[i].k+pool[j].k),join(pool[i].m,pool[j].m,m));
  while(!work.empty()){
   int i=work.front();work.pop_front();if(!live(H,i))continue;
   for(int j:es)for(int d=0;d<2;d++)add(H,min(4,pool[i].k+pool[j].k),join(pool[d?i:j].m,pool[d?j:i].m,0));}
  int ch[2]={};for(int m=0;m<2;m++)for(int i:flat(H))ch[m]+=add(E,pool[i].k,seal(pool[i].m,m));
  printf("round=%d E",rd);sizes(E);printf(" H");sizes(H);printf(" additions regular/short=%d/%d\n",ch[0],ch[1]);fflush(stdout);
  if(!ch[0]&&!ch[1])break;
 }
 auto es=flat(E),hs=flat(H);int ns[3]={},nx[2]={},seals[2]={};
 for(int k=0;k<5;k++)ck(has(E[k],key(leaf[k])));
 for(int i:es)for(int j:es)for(int m=0;m<3;m++){ck(has(H[min(4,pool[i].k+pool[j].k)],join(pool[i].m,pool[j].m,m)));ns[m]++;}
 for(int i:hs)for(int j:es)for(int d=0;d<2;d++){ck(has(H[min(4,pool[i].k+pool[j].k)],join(pool[d?i:j].m,pool[d?j:i].m,0)));nx[d]++;}
 for(int m=0;m<2;m++)for(int i:hs){ck(has(E[pool[i].k],seal(pool[i].m,m)));seals[m]++;}
 printf("frozen: leaves=5 seeds=%d,%d,%d extensions=%d,%d seals=%d,%d\n",ns[0],ns[1],ns[2],nx[0],nx[1],seals[0],seals[1]);
 for(int m=0;m<2;m++)for(int lower:{3,4}){int checks=0,fails=0,lp=160001,hp=0,ld=401,hd=0;
  for(int i:hs){Mat t=lift(seal(pool[i].m,m));for(int k=0;k<=4;k++)if(pool[i].k+k>=lower){
   auto[p,d]=close(t,leaf[k]);lp=min(lp,p);hp=max(hp,p);ld=min(ld,d);hd=max(hd,d);checks++;fails+=!p;}}
  printf("root short=%d rim>=%d checks=%d fails=%d diagonal=%d..%d closing pairs=%d..%d\n",m,lower,checks,fails,ld,hd,lp,hp);}
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'q.cpp';p.write_text(src)
    subprocess.run(['g++','-O3','-march=native','-std=c++17',str(p),'-o',d+'/q'],check=True)
    subprocess.run([d+'/q'],check=True,timeout=277)
```
