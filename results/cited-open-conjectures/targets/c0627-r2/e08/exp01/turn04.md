```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Rebuild and consume the class table in the same run: /tmp is not persistent.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using A=array<int,5>;
int pw[]={1,3,9,27,81,243},fac[]={1,1,2,6,24,120,720,5040,40320,362880,3628800};
int D[243][5],plus3[243][243],neg3[243],del3[5][243],perm4[24][81],C[86][6];
int rankpack[1<<20];vector<int> unpack;vector<unsigned> tab;
struct Parent{A f;int syn[9],aut=0;unsigned char norm[243]{},sz[243]{};};
vector<Parent>P(1);
struct K{unsigned char f[5];int aut;};
vector<K> kernels;
int rk(const A&s){int r=0;for(int j=0;j<5;j++)r+=C[(s[j]>>4)+j][j+1];return r;}
int pack(const A&s){int r=0;for(int j=0;j<5;j++)r|=(s[j]&15)<<(4*j);return r;}
int rt(int*u,int x){while(u[x]!=x){u[x]=u[u[x]];x=u[x];}return x;}
void merge(int*u,const A&b){
 int t[243]={};for(int j=0;j<5;j++)for(int x=0;x<pw[j];x++){
  t[x+pw[j]]=plus3[t[x]][b[j]];t[x+2*pw[j]]=plus3[t[x+pw[j]]][b[j]];}
 for(int x=0;x<243;x++){int a=rt(u,x),c=rt(u,t[x]);u[max(a,c)]=min(a,c);}
}
void parent(const A&f,int key){
 int id=P.size(),cols[9],uf[243];iota(uf,uf+243,0);Parent p{};p.f=f;
 for(int j=0;j<4;j++){cols[j]=pw[j];int x=0;for(int i=0;i<5;i++)x+=D[f[i]][j]*pw[i];p.syn[j]=neg3[x];}
 for(int j=0;j<5;j++){cols[4+j]=f[j];p.syn[4+j]=pw[j];}
 int ties=1;
 for(int j=0;j<5;){int l=j+1;while(l<5&&f[l]==f[j])l++;ties*=fac[l-j];
  for(int i=j+1;i<l;i++){A a={1,3,9,27,81};swap(a[j],a[i]);merge(uf,a);}j=l;}
 for(int mask=0;mask<512;mask++)if(__builtin_popcount((unsigned)mask)==4){
  int b[4],co[5],nb=0,nc=0;for(int j=0;j<9;j++)if(mask>>j&1)b[nb++]=cols[j];else co[nc++]=j;
  int coords[81],im[81]={};fill(coords,coords+81,-1);coords[0]=0;bool ok=true;
  for(int j=0;j<4;j++){if(coords[b[j]]>=0){ok=false;break;}
   for(int x=0;x<pw[j];x++){int y=im[x+pw[j]]=plus3[im[x]][b[j]],z=im[x+2*pw[j]]=plus3[y][b[j]];
    coords[y]=x+pw[j];coords[z]=x+2*pw[j];}}
  if(!ok)continue;
  for(int pi=0;pi<24;pi++){
   A s;for(int j=0;j<5;j++)s[j]=16*perm4[pi][coords[cols[co[j]]]]+co[j];
   sort(s.begin(),s.end());int k=rk(s);
   if(!tab[k])tab[k]=(unsigned(id)<<14)|rankpack[pack(s)];else assert(int(tab[k]>>14)==id);
   if(k==key){p.aut+=ties;A a;bool same=true;for(int j=0;j<5;j++){a[j]=p.syn[s[j]&15];same&=a[j]==pw[j];}
    if(!same)merge(uf,a);}
  }
 }
 for(int x=0;x<243;x++){p.norm[x]=rt(uf,x);p.sz[p.norm[x]]++;}
 assert(p.aut&&fac[9]%p.aut==0);P.push_back(p);
}
void classify(){
 C[0][0]=1;for(int i=1;i<=85;i++){C[i][0]=1;for(int j=1;j<=5;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 for(int x=0;x<243;x++)for(int j=0;j<5;j++)D[x][j]=x/pw[j]%3;
 for(int x=0;x<243;x++){
  for(int j=0;j<5;j++){neg3[x]+=(3-D[x][j])%3*pw[j];del3[j][x]=x%pw[j]+x/pw[j+1]*pw[j];}
  for(int y=0;y<243;y++)for(int j=0;j<5;j++)plus3[x][y]+=(D[x][j]+D[y][j])%3*pw[j];
 }
 array<int,4>a={0,1,2,3};int pi=0;do{
  for(int x=0;x<81;x++)for(int j=0;j<4;j++)perm4[pi][x]+=D[x][a[j]]*pw[j];pi++;
 }while(next_permutation(a.begin(),a.end()));
 for(int i=0;i<(1<<20);i++){int used=0;bool ok=true;for(int j=0;j<5;j++){
  int v=i>>(4*j)&15;if(v>=9||(used>>v&1)){ok=false;break;}used|=1<<v;}
  if(ok){rankpack[i]=unpack.size();unpack.push_back(i);}}
 tab.resize(C[85][5]);int key=0;
 for(int e=0;e<81;e++)for(int d=0;d<=e;d++)for(int c=0;c<=d;c++)for(int b=0;b<=c;b++)for(int a=0;a<=b;a++,key++)
  if(!tab[key])parent({a,b,c,d,e},key);
 assert(P.size()==37160&&int(tab.size())==key);
 vector<unsigned char>seen(P.size()*243);U mass=0;
 for(int id=1;id<int(P.size());id++)for(int v=0;v<243;v++){
  const auto&p=P[id];int first=id*243+v;if(p.norm[v]!=v||seen[first])continue;
  int col[10];for(int j=0;j<5;j++){col[j]=pw[j];col[5+j]=p.f[j]+81*D[v][j];}
  int same=0;
  for(int h=0;h<10;h++){int z=col[h];if(!z)continue;
   int t=0;while(!D[z][t])t++;int du=del3[t][z];A s;int vals[5];
   for(int j=0;j<5;j++){int x=h==5+j?pw[t]:col[5+j],u=vals[j]=D[x][t]*D[z][t]%3;
    int f=plus3[del3[t][x]][u==0?0:u==1?neg3[du]:du];s[j]=16*f+j;}
   sort(s.begin(),s.end());unsigned k=tab[rk(s)];assert(k);int id2=k>>14,co=unpack[k&16383],w=0;
   for(int j=0;j<5;j++){int u=vals[s[j]&15],y=P[id2].syn[co>>(4*j)&15];
    w=plus3[w][u==0?0:u==1?y:neg3[y]];}
   int addr=id2*243+P[id2].norm[w];seen[addr]=1;same+=(addr==first);
  }
  assert(same&&p.aut%p.sz[v]==0);K k{};k.aut=same*(p.aut/p.sz[v]);assert(fac[10]%k.aut==0);
  for(int j=0;j<5;j++)k.f[j]=col[5+j];kernels.push_back(k);mass+=fac[10]/k.aut;
 }
 assert(kernels.size()==679054&&mass==1506472167928ULL);
 vector<unsigned>().swap(tab);vector<Parent>().swap(P);
}
struct Bits{U a[4]{};};
bool hit(const Bits&x,const Bits&y){return (x.a[0]&y.a[0])||(x.a[1]&y.a[1])||(x.a[2]&y.a[2])||(x.a[3]&y.a[3]);}
struct Node{int par=-1,j=0,cost=0,loss=0,m0=9,code=0;array<int,18>n{};};
struct Miss{int id,ni;unsigned char m;};
vector<Node> nodes(1);vector<Miss> miss;
unsigned char dot3[243][243];int weights[243];Bits allow3[243][3];
void screen(){
 for(size_t i=0;i<nodes.size();i++){Node p=nodes[i];if(p.cost==4)continue;for(int j=p.j;j<10;j++){
  int v=p.code>>(2*j)&3;if(v==2)continue;Node q;q.par=i;q.j=j;q.cost=p.cost+1;q.loss=v+1;
  q.m0=max(9,5+3*q.cost);q.code=p.code+(1<<(2*j));nodes.push_back(q);}}
 assert(nodes.size()==891);U totals[18]{};
 for(auto&p:nodes){int dp[13]={1};for(int j=0;j<10;j++){
  int l=p.code>>(2*j)&3,nx[13]={};
  for(int d=3*l;d<=min(7,3*l+2);d++)for(int s=d;s<=12;s++)nx[s]+=dp[s-d];
  copy(nx,nx+13,dp);}
  for(int m=9;m<=17;m++){p.n[m]=dp[m-5];totals[m]+=p.n[m];}}
 const int expected[]={715,2002,5005,11440,24300,48520,91828,165760,286780};
 for(int m=9;m<=17;m++)assert(totals[m]==U(expected[m-9]));
 for(int v=0;v<243;v++)for(int j=0;j<5;j++)weights[v]+=D[v][j];
 for(int x=0;x<243;x++)for(int v=0;v<243;v++){
  int d=0;for(int j=0;j<5;j++)d+=D[x][j]*D[v][j];d%=3;dot3[x][v]=d;
  for(int l=1;l<=2;l++)if(d<=2-l)allow3[x][l].a[v/64]|=U(1)<<(v%64);}
 int dr[21],er[21];for(int s=0;s<=20;s++){
  int L=3*s;dr[s]=L<=45?max(9,45-L):18;er[s]=min(dr[s],max({9,22-L,L-1}));}
 vector<Bits> cap(nodes.size());for(auto&x:cap[0].a)x=~U(0);
 U dMask[18]{},dExact[18]{},eMask[18]{},eExact[18]{},labeled[18]{};
 int affected[18]{},anyclass=0;
 for(int id=0;id<int(kernels.size());id++){
  const auto&k=kernels[id];Bits direct[18]{},either[18]{};int col[10];
  for(int j=0;j<5;j++){col[j]=pw[j];col[5+j]=k.f[j];}
  for(int v=0;v<243;v++){int s=weights[v];for(int j=0;j<5;j++)s+=dot3[k.f[j]][v];U bit=U(1)<<(v%64);
   if(dr[s]<=17)direct[dr[s]].a[v/64]|=bit;if(er[s]<=17)either[er[s]].a[v/64]|=bit;}
  for(int m=10;m<=17;m++)for(int w=0;w<4;w++){
   direct[m].a[w]|=direct[m-1].a[w];either[m].a[w]|=either[m-1].a[w];}
  bool seen[18]{},any=false;
  for(int i=0;i<int(nodes.size());i++){const auto&p=nodes[i];Bits&b=cap[i];
   if(i){const auto&u=allow3[col[p.j]][p.loss];for(int w=0;w<4;w++)b.a[w]=cap[p.par].a[w]&u.a[w];}
   if(hit(b,direct[p.m0]))continue;
   int dm=p.m0;while(dm<=17&&!hit(b,direct[dm])){dMask[dm]++;dExact[dm]+=p.n[dm];dm++;}
   for(int m=p.m0;m<dm&&!hit(b,either[m]);m++){
    assert(p.n[m]);eMask[m]++;eExact[m]+=p.n[m];labeled[m]+=U(fac[10]/k.aut)*p.n[m];seen[m]=any=true;
    miss.push_back({id,i,(unsigned char)m});}
  }
  anyclass+=any;for(int m=9;m<=17;m++)affected[m]+=seen[m];
 }
 printf("m directMissMasks directMissExact bothMissMasks bothMissExact affectedClasses bothMissExactLabeled\n");
 for(int m=9;m<=17;m++)printf("%d %llu %llu %llu %llu %d %llu\n",m,(unsigned long long)dMask[m],
  (unsigned long long)dExact[m],(unsigned long long)eMask[m],(unsigned long long)eExact[m],affected[m],(unsigned long long)labeled[m]);
 printf("affected classes %d; (class,mask,m) misses %zu\n",anyclass,miss.size());fflush(stdout);
}
// Covers all high-trit shifts for one projective direction, testing both signs.
int enc[243][243],ne[243][243],wt[243][243],nw[243][243],guard=0;
vector<int> directions;
void initlift(){
 for(int j=0;j<5;j++)guard|=16<<(5*j);
 for(int r=0;r<243;r++)for(int u=0;u<243;u++)for(int j=0;j<5;j++){
  int x=D[r][j]+3*D[u][j],y=(9-x)%9;enc[r][u]|=x<<(5*j);ne[r][u]|=y<<(5*j);wt[r][u]+=x;nw[r][u]+=y;}
 for(int a=1;a<243;a++){int j=0;while(!D[a][j])j++;if(D[a][j]==1)directions.push_back(a);}
 stable_sort(directions.begin(),directions.end(),[](int a,int b){int x=0,y=0;
  for(int j=0;j<5;j++){x+=D[a][j]!=0;y+=D[b][j]!=0;}return x<y;});
 assert(directions.size()==121);
}
bool allshift(int a,const int*W,const int*c,const unsigned char*good){
 int pos[2][243],neg[2][243],valid[243],n=0;
 for(int i=0;i<2;i++){int r=i?W[a]:a;
  for(int u=0;u<243;u++){
   pos[i][u]=((c[i]-enc[r][u])&guard)==guard?wt[r][u]:95;
   neg[i][u]=((c[i]-ne[r][u])&guard)==guard?nw[r][u]:95;
  }}
 for(int u=0;u<243;u++)if(pos[0][u]<95||neg[0][u]<95)valid[n++]=u;
 for(int b=0;b<243;b++){bool yes=false;
  for(int t=0;t<n;t++){int u=valid[t],v=plus3[W[u]][b];
   if(good[pos[0][u]+pos[1][v]]||good[neg[0][u]+neg[1][v]]){yes=true;break;}}
  if(!yes)return false;}
 return true;
}
void coarse(){
 initlift();unsigned char good[18][191]{};
 for(int m=9;m<=17;m++)for(int L=0;L<=80;L++)good[m][L]=(45-m<=L&&L<=45)||(22-m<=L&&L<=m+1);
 // The componentwise minima need not occur simultaneously. Success with
 // these smaller caps certifies every exact cap represented by this record.
 vector<unsigned char>status(miss.size());int W[243],prev=-1;U trials=0;
 auto start=chrono::steady_clock::now();bool timeout=false;int ends[]={1,5,21,121},lo=0;
 for(int end:ends){
  for(size_t i=0;i<miss.size();i++)if(!status[i]){
   if((i%256==0||trials%1024==0)&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>185){timeout=true;break;}
   auto [id,ni,mc]=miss[i];int m=mc;const auto&p=nodes[ni];const auto&k=kernels[id];
   if(prev!=id){prev=id;for(int u=0;u<243;u++){
    W[u]=0;for(int j=0;j<5;j++)W[u]+=pw[j]*dot3[k.f[j]][u];}}
   int c[2]={guard,guard},extra=m-5-3*p.cost;
   for(int j=0;j<10;j++){int l=p.code>>(2*j)&3;
    int bound=8-3*l-min({extra,2,7-3*l});assert(1<=bound&&bound<=8);c[j/5]+=bound<<(5*(j%5));}
   for(int d=lo;d<end;d++){trials++;if(allshift(directions[d],W,c,good[m])){status[i]=1;break;}}
   if(end==121&&!status[i])status[i]=2;
  }
  if(timeout)break;lo=end;
 }
 U cnt[18][3]{},exact[18][3]{};
 for(size_t i=0;i<miss.size();i++){auto r=miss[i];cnt[r.m][status[i]]++;exact[r.m][status[i]]+=nodes[r.ni].n[r.m];}
 printf("coarse signed-lift universal-direction trials %llu; time limit reached %d\n",(unsigned long long)trials,timeout);
 printf("m provedMasks provedExact exhaustedMasks exhaustedExact pendingMasks pendingExact\n");
 for(int m=9;m<=17;m++)printf("%d %llu %llu %llu %llu %llu %llu\n",m,(unsigned long long)cnt[m][1],
  (unsigned long long)exact[m][1],(unsigned long long)cnt[m][2],(unsigned long long)exact[m][2],
  (unsigned long long)cnt[m][0],(unsigned long long)exact[m][0]);
 int n=0;for(size_t i=0;i<miss.size()&&n<12;i++)if(status[i]==2){auto r=miss[i];auto&k=kernels[r.id];
  printf("coarse exception id=%d F=%u,%u,%u,%u,%u lossMask=%d m=%d represented=%d\n",
   r.id,k.f[0],k.f[1],k.f[2],k.f[3],k.f[4],nodes[r.ni].code,int(r.m),nodes[r.ni].n[r.m]);n++;}
}
int main(){classify();screen();coarse();}
'''
with TemporaryDirectory(prefix="anchored-egz-") as tmp:
    work = Path(tmp)
    (work/"search.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", "search.cpp", "-o", "search"],
                   cwd=work, check=True)
    subprocess.run(["./search"], cwd=work, check=True)
```
