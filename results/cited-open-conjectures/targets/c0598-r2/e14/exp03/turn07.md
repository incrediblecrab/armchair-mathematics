```python
import shutil, subprocess, tempfile
from pathlib import Path

# Next capacity layer: 41 edges and Delta(H)<=6. Total entrance
# incidence is 21, 22, or 23. Enumerate A first this time, so that
# impossible column types and disjoint-triple pairs prune generation.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <map>
#include <set>
using namespace std;
using V=vector<int>;
using D=array<array<unsigned char,15>,15>;
int pc(int v){return __builtin_popcount(v);}
int lb(int v){return __builtin_ctz(v);}
int ix[7][7],ea[21],eb[21],inside[128],im[5040][128];
unsigned char bad[4][32768],subm[256][128];bool pathword[32768];
int project(const int*h,int S){
 int m=0,k=0;for(int a=S;a;a&=a-1){int i=lb(a);
 for(int b=a&(a-1);b;b&=b-1)m|=((h[i]>>lb(b))&1)<<k++;}
 return m;
}
struct Root{
 int mask,deg[7];V aut;bool unary[128];unsigned char pair[128][128];
 vector<pair<int,int>> three;
};
vector<Root> roots;
void setup(){
 int k=0;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
  ix[i][j]=ix[j][i]=k;ea[k]=i;eb[k++]=j;
 }
 for(int s=0;s<128;s++)for(int i=0;i<21;i++)
  if((s>>ea[i]&1)&&(s>>eb[i]&1))inside[s]|=1<<i;
 array<int,6> p={0,1,2,3,4,5};
 do{
  int h[8]={};
  for(int j=1;j<6;j++)h[p[j]]|=1<<p[j-1],h[p[j-1]]|=1<<p[j];
  pathword[project(h,63)]=true;
  for(int a=1;a<=3;a++){
   int r=6-a,S=(1<<r)-1,b=project(h,S),k=r*(r-1)/2;
   for(int j=r;j<6;j++)b|=(h[j]&S)<<k,k+=r;
   bad[a][b]|=1<<project(h,63^S);
  }
 }while(next_permutation(p.begin(),p.end()));
 for(int S=1;S<256;S++)for(int u=0;u<128;u++){
  int x=0,l=0;for(int t=S;t;t&=t-1)x|=((u>>lb(t))&1)<<l++;
  subm[S][u]=x;
 }
 array<int,7> q={0,1,2,3,4,5,6};k=0;
 do{
  for(int s=1;s<128;s++)im[k][s]=im[k][s&(s-1)]|1<<q[lb(s)];k++;
 }while(next_permutation(q.begin(),q.end()));
 vector<bool> seen(1<<21);
 for(int m=0;m<1<<21;m++){
  if(seen[m])continue;
  int deg[7]={},h[8]={128,128,128,128,128,128,128,127};V ed,aut;
  for(int t=m;t;t&=t-1){int k=lb(t),a=ea[k],b=eb[k];
   deg[a]++;deg[b]++;h[a]|=1<<b;h[b]|=1<<a;ed.push_back(k);}
  if(*max_element(deg,deg+7)>3)continue;
  for(int p=0;p<5040;p++){int u=0;
   for(int k:ed)u|=inside[im[p][(1<<ea[k])|(1<<eb[k])]];
   seen[u]=true;if(u==m)aut.push_back(p);
  }
  bool ok=true;for(int S=0;S<256;S++)if(pc(S)==6&&pathword[project(h,S)])ok=false;
  if(!ok)continue;
  roots.emplace_back();auto &R=roots.back();R.mask=m;R.aut=aut;
  copy(deg,deg+7,R.deg);fill(R.unary,R.unary+128,true);
  for(auto &row:R.pair)fill(row,row+128,3);
  for(int S=0;S<256;S++){
   int n=pc(S);if(n<3||n>5)continue;int b=project(h,S);
   if(n==3)R.three.push_back({S,b});
   if(n==4)for(int u=0;u<128;u++)for(int v=0;v<=u;v++){
    R.pair[u][v]&=~bad[2][b|(subm[S][u]<<6)|(subm[S][v]<<10)];
    R.pair[v][u]=R.pair[u][v];
   }
   if(n==5)for(int u=0;u<128;u++)if(bad[1][b|(subm[S][u]<<10)])R.unary[u]=false;
  }
 }
}
Root* R;int z,triples,room[7],C[15],hi[15],fixedG[23],ad[23],may[23];
V opts,columns;int suffix[130];
struct Tri{int a,b,c,v;};vector<Tri> ts;
long long configs,tables,degreeok,triok,nodes,leaves,freegraphs,open,resist,fullwins;
bool tighten(D&d,bool triples_on){
 bool ch;
 do{
  ch=false;int L[15]={},U[15]={},caps=0,lo=0,up=0;
  for(int i=0;i<15;i++){
   for(int j=0;j<15;j++)if(i!=j){L[i]+=d[i][j]==2;U[i]+=d[i][j]!=1;}
   if(L[i]>hi[i]||U[i]==0)return false;
   caps+=min(hi[i],U[i]);lo+=L[i];up+=U[i];
  }
  if(lo>82||up<82||caps<82)return false;
  for(int i=0;i<15;i++){
   int lower=max(1,min(hi[i],U[i])-(caps-82));
   int v=(lo==82||L[i]==hi[i])?1:(up==82||U[i]==lower)?2:0;
   if(v)for(int j=0;j<15;j++)if(d[i][j]==3){d[i][j]=d[j][i]=v;ch=true;}
  }
  if(triples_on)for(auto [a,b,c,ok]:ts){
   int x=d[a][b],y=d[a][c],w=d[b][c],v=ok;
   if(x!=3)v&=x==1?85:170;if(y!=3)v&=y==1?51:204;if(w!=3)v&=w==1?15:240;
   if(!v)return false;
   int X=!!(v&85)+2*!!(v&170),Y=!!(v&51)+2*!!(v&204),W=!!(v&15)+2*!!(v&240);
   if(x!=X||y!=Y||w!=W)ch=true;
   d[a][b]=d[b][a]=X;d[a][c]=d[c][a]=Y;d[b][c]=d[c][b]=W;
  }
 }while(ch);
 return true;
}
bool path(int i,int allowed,int left){
 int t=ad[i]&allowed;if(left==1)return t;
 int next=allowed&~may[i]&~(1<<i);
 for(;t;t&=t-1)if(path(lb(t),next,left-1))return true;
 return false;
}
// Fixed-point game on ordered cop tuples. The first r vertices are the
// robber's territory, and the graph on n vertices is the mobile cops' arena.
bool win(const int*h,int n,int r,int nc){
 int U=(1<<r)-1,N[23],sz=1;
 for(int i=0;i<n;i++)N[i]=(h[i]&((1<<n)-1))|(1<<i);
 for(int i=0;i<nc;i++)sz*=n;
 V W(sz),f(sz),temp(sz);
 for(int t=0;t<sz;t++){int q=t,s=0;
  for(int k=0;k<nc;k++,q/=n)s|=N[q%n];W[t]=s&U;}
 while(true){
  for(int t=0;t<sz;t++){
   if(W[t]==U)return true;
   int v=0;for(int j=0;j<r;j++)if(!(N[j]&U&~W[t]))v|=1<<j;f[t]=v;
  }
  int stride=1;
  for(int k=0;k<nc;k++,stride*=n){
   for(int t=0;t<sz;t++){
    int i=(t/stride)%n,base=t-i*stride,s=0;
    for(int q=N[i];q;q&=q-1)s|=f[base+lb(q)*stride];
    temp[t]=s;
   }
   f.swap(temp);
  }
  bool changed=false;for(int t=0;t<sz;t++){int x=W[t]|f[t];changed|=x!=W[t];W[t]=x;}
  if(!changed)return false;
 }
}
void dfs(D d){
 nodes++;if(!tighten(d,true))return;
 copy(fixedG,fixedG+23,ad);copy(ad,ad+23,may);
 int a=-1,b=-1,mn=16;
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++){
  if(d[i][j]&2)may[i]|=1<<j,may[j]|=1<<i;
  if(d[i][j]==2)ad[i]|=1<<j,ad[j]|=1<<i;
 }
 for(int i=0;i<15;i++){
  int m=may[i]^ad[i];if(m&&pc(m)<mn){mn=pc(m);a=i;b=lb(m);}
 }
 if(a<0)leaves++;
 for(int i=0;i<23;i++)if(path(i,8388607^(1<<i),5))return;
 if(a<0)freegraphs++;
 for(int i=0;i<23;i++)for(int j=0;j<23;j++)
  if(i!=j&&!(may[i]&~(ad[j]|(1<<j))))return;
 if(a>=0){
  d[a][b]=d[b][a]=1;dfs(d);d[a][b]=d[b][a]=2;dfs(d);return;
 }
 int reached=1;
 for(int m=1;m;){int s=0;for(;m;m&=m-1)s|=ad[lb(m)]&32767;
  m=s&~reached;reached|=m;}
 if(reached!=32767)return;
 open++;if(win(ad,15,15,2))return;
 for(int j=0;j<7;j++){
  int h[17]={};for(int i=0;i<15;i++){
   h[i]=ad[i]&32767;if(C[i]>>j&1)h[i]|=1<<15,h[15]|=1<<i;
  }
  h[15]|=1<<16;h[16]=1<<15;
  if(win(h,17,15,2))return;
 }
 resist++;
 if(win(ad,23,23,3)){fullwins++;return;}
 printf("COUNTEREXAMPLE G adjacency masks:");for(int i:ad)printf(" %d",i);puts("");fflush(stdout);
}
void finish(){
 int k=0;for(int s:columns)C[k++]=s;
 for(int i=0;i<7;i++){
  if(room[i]&&!R->unary[1<<i])return;
  for(int j=0;j<room[i];j++)C[k++]=1<<i;
 }
 assert(k==15-z);for(;k<15;k++)C[k]=0;
 tables++;D d{};
 for(int i=0;i<15;i++){
  hi[i]=min(6,7-pc(C[i]));
  for(int j=0;j<i;j++){
   int v=R->pair[C[i]][C[j]];if(!C[i]&&!C[j])v&=1;
   if(!v)return;d[i][j]=d[j][i]=v;
  }
 }
 if(!tighten(d,false))return;degreeok++;ts.clear();
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++)for(int k=j+1;k<15;k++){
  int v=255;
  for(auto [S,b]:R->three)
   v&=~bad[3][b|(subm[S][C[i]]<<3)|(subm[S][C[j]]<<6)|(subm[S][C[k]]<<9)];
  if(triples&C[i]&C[j]&C[k])v&=23;
  if(!v)return;if(v!=255)ts.push_back({i,j,k,v});
 }
 if(!tighten(d,true))return;triok++;
 fill(fixedG,fixedG+23,0);
 for(int i=0;i<15;i++)for(int t=C[i];t;t&=t-1){
  int j=15+lb(t);fixedG[i]|=1<<j;fixedG[j]|=1<<i;
 }
 for(int i=15;i<22;i++)fixedG[i]|=1<<22,fixedG[22]|=1<<i;
 for(int t=R->mask;t;t&=t-1){int k=lb(t),a=ea[k]+15,b=eb[k]+15;fixedG[a]|=1<<b;fixedG[b]|=1<<a;}
 dfs(d);
}
void gen(int pos,int cost,int need){
 if(!cost){if(!need)finish();return;}
 if(pos==(int)opts.size()||(need&~suffix[pos]))return;
 int top=pc(opts[pos]);
 if(2*pc(need)>cost*min(top,cost+1))return;
 for(int i=0;i<7;i++){
  int n=pc(need&inside[127])-pc(need&inside[127^(1<<i)]);
  if(n>cost||n>room[i]*(top-1))return;
 }
 for(int j=pos;j<(int)opts.size();j++){
  int s=opts[j],c=pc(s)-1;if(c>cost)continue;
  if(2*pc(need)>cost*(c+1))break;
  if(need&~suffix[j])break;
  bool ok=true;for(int t=s;t;t&=t-1)if(!room[lb(t)])ok=false;
  if(!ok)continue;
  for(int u:columns)if(!R->pair[s][u]){ok=false;break;}
  if(!ok)continue;
  for(int t=s;t;t&=t-1)room[lb(t)]--;
  columns.push_back(s);gen(j,cost-c,need&~inside[s]);columns.pop_back();
  for(int t=s;t;t&=t-1)room[lb(t)]++;
 }
}
void run(int large,int count,int zeros){
 z=zeros;configs=tables=degreeok=triok=nodes=leaves=freegraphs=open=resist=fullwins=0;
 for(auto &r:roots){
  R=&r;
  for(int L=0;L<128;L++){
   if(pc(L)!=count)continue;
   bool ok=true;for(int p:r.aut)if(im[p][L]<L){ok=false;break;}
   if(!ok)continue;
   triples=127^L;int total=0;
   for(int i=0;i<7;i++){room[i]=(L>>i&1)?large:3;total+=room[i];if(room[i]+r.deg[i]>6)ok=false;}
   if(!ok)continue;configs++;
   opts.clear();int cost=total-15+z;
   for(int n=min(6,cost+1);n>=2;n--)for(int s=1;s<127;s++)
    if(pc(s)==n&&r.unary[s]&&(!z||r.pair[s][0]))opts.push_back(s);
   suffix[opts.size()]=0;for(int j=int(opts.size())-1;j>=0;j--)suffix[j]=suffix[j+1]|inside[opts[j]];
   gen(0,cost,inside[triples]&~r.mask);
  }
 }
 printf("large_size=%d count=%d zero_cols=%d root_configs=%lld tables_after_unary_prefix_filters=%lld degree=%lld triple=%lld dfs=%lld fixed_leaves=%lld path_free_leaves=%lld open_leaves=%lld individually_resistant_7=%lld full_3win=%lld\n",
  large,count,z,configs,tables,degreeok,triok,nodes,leaves,freegraphs,open,resist,fullwins);fflush(stdout);
}
int main(){
 setup();printf("P6-free subcubic root types %zu\n",roots.size());fflush(stdout);
 for(int z=0;z<=2;z++)run(3,0,z);
 for(int z=0;z<=1;z++)run(4,1,z);
 run(5,1,0);run(4,2,0);
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "scan.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    str(p / "scan.cc"), "-o", str(p / "scan")], check=True)
    try:
        subprocess.run([str(p / "scan")], timeout=277, check=True)
    except subprocess.TimeoutExpired:
        print("Only strata with a totals line finished.")
```
