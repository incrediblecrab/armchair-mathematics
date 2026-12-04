```python
from pathlib import Path
import tempfile, subprocess
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using G=array<unsigned,22>; using V=vector<int>;
int pc(unsigned x){return __builtin_popcount(x);}
int lb(unsigned x){return __builtin_ctz(x);}
void edge(G&g,int a,int b){g[a]^=1u<<b;g[b]^=1u<<a;}
struct Canon{
 const G&g; int n; G best;
 void go(array<unsigned,22> p,int k){
  for(;;){
   int old=k;
   auto sources=p;
   for(int s=0;s<old;s++){
    array<unsigned,22> q; int j=0;
    for(int i=0;i<k;i++){
     if(!(p[i]&(p[i]-1))){q[j++]=p[i];continue;}
     unsigned bins[4]={};
     for(unsigned z=p[i];z;z&=z-1){int v=lb(z);bins[pc(g[v]&sources[s])]|=1u<<v;}
     for(unsigned b:bins)if(b)q[j++]=b;
    }
    copy_n(q.begin(),j,p.begin());k=j;
   }
   if(k==old)break;
  }
  if(k==n){
   G a{};int inv[22];
   for(int i=0;i<n;i++)inv[lb(p[i])]=i;
   for(int i=0;i<n;i++)for(unsigned z=g[lb(p[i])];z;z&=z-1)a[i]|=1u<<inv[lb(z)];
   if(a<best)best=a;
   return;
  }
  int j=-1;
  for(int i=0;i<k;i++)if(pc(p[i])>1 && (j<0||pc(p[i])<pc(p[j])))j=i;
  unsigned seen=0;
  for(unsigned z=p[j];z;z&=z-1){
   int v=lb(z);bool twin=false;
   for(unsigned h=seen;h;h&=h-1){int w=lb(h);if(!((g[v]^g[w])&~((1u<<v)|(1u<<w)))){twin=true;break;}}
   if(twin)continue;
   seen|=1u<<v;auto q=p;copy_backward(q.begin()+j+1,q.begin()+k,q.begin()+k+1);
   q[j]=1u<<v;q[j+1]=p[j]^q[j];go(q,k+1);
  }
 }
 Canon(const G&g,int n):g(g),n(n){best.fill(~0u);array<unsigned,22> p{};p[0]=(1u<<n)-1;go(p,1);}
};
struct Colour{
 int n,c[22]{},o[22],en[22]{},tn[22]{},es[22][3],ts[22][3][2];
 Colour(const G&g,int n,int constrained):n(n){
  unsigned done=0;
  for(int k=0;k<n;k++){
   int hi=-1;
   for(int v=0;v<n;v++)if(!(done>>v&1)){
    int score=100*pc(done&g[v])+pc(g[v]);
    for(unsigned z=g[v]&((1u<<constrained)-1);z;z&=z-1){
     int w=lb(z);if(pc(g[w])!=3)continue;
     int d=pc(g[w]&done);score+=(d==2?310:d==1?23:0);
    }
    if(score>hi)hi=score,o[k]=v;
   }
   int v=o[k];
   for(unsigned z=g[v]&done;z;z&=z-1)es[k][en[k]++]=lb(z);
   for(unsigned z=g[v]&((1u<<constrained)-1);z;z&=z-1){
    int w=lb(z);unsigned h=g[w]&done;
    if(pc(h)==2 && pc(g[w])==3){
     int a=tn[k]++;ts[k][a][0]=lb(h);ts[k][a][1]=lb(h&(h-1));
    }
   }
   done|=1u<<v;
  }
 }
 bool dfs(int k,int used,int cap){
  if(k==n)return true;
  unsigned m=(1u<<min(used+1,cap))-1;
  for(int j=0;j<en[k];j++)m&=~c[es[k][j]];
  for(int j=0;j<tn[k];j++){int a=c[ts[k][j][0]],b=c[ts[k][j][1]];if(a==b)m&=~a;else m&=a|b;}
  for(;m;m&=m-1){int i=lb(m);c[o[k]]=1u<<i;if(dfs(k+1,max(i+1,used),cap))return true;}
  return false;
 }
};
bool pm(const G&g,unsigned z){
 if(!z)return true;
 int i=lb(z);z^=1u<<i;
 for(unsigned w=g[i]&z;w;w&=w-1)if(pm(g,z^(w&-w)))return true;
 return false;
}
using Perm=array<int,5>;
struct Mark{G g{};int d=0,r=0;vector<array<int,32>> aut;};
vector<Mark> marks;
int markimage(int m,Perm p){
 int a[5][5],k=0,y=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)a[i][j]=a[j][i]=k++;
 k=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,k++)if(m>>k&1)y|=1<<a[p[i]][p[j]];
 return y;
}
void make_marks(){
 Perm id{0,1,2,3,4};
 vector<Perm> H{id,{1,0,3,2,4},{2,3,0,1,4},{3,2,1,0,4}};
 for(int m=0;m<1024;m++){
  Mark M;int k=0;bool ok=true;
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,k++)if(m>>k&1)edge(M.g,i,j);
  for(int i=0;i<5;i++){if(pc(M.g[i])>2)ok=false;M.d+=2-pc(M.g[i]);}
  if(!ok||!M.d)continue;
  set<int> orbit;Perm p=id;
  do{
   int y=markimage(m,p);if(y<m){ok=false;break;}orbit.insert(y);
   if(y==m){
    array<int,32> f{};for(int z=1;z<32;z++)f[z]=f[z&(z-1)]|(1<<p[lb(z)]);
    M.aut.push_back(f);
   }
  }while(next_permutation(p.begin(),p.end()));
  if(!ok)continue;
  for(int z:orbit){int a=z;for(auto h:H)a=min(a,markimage(z,h));M.r+=a==z;}
  marks.push_back(M);
 }
}
long long construction[11]{},nofour[11]{},impossible[11]{},trials[11]{};
set<G> unique4[11],uniqueInf[11]; G g;
int u[12],amt[12],len,need[5]; Mark *mp;
void attach(int i,const V&aut){
 if(i==len){
  long long wt=mp->r*mp->aut.size()/aut.size();
  int d=mp->d;construction[d]+=wt;trials[d]++;
  Colour s(g,17,12);
  if(!s.dfs(0,0,4)){
   nofour[d]+=wt;G key=Canon(g,17).best;unique4[d].insert(key);
   if(!s.dfs(0,0,17)){impossible[d]+=wt;uniqueInf[d].insert(key);}
   else if(unique4[d].count(key) && unique4[d].size()-uniqueInf[d].size()<6){
    printf("LOCAL CANDIDATE adjacency masks:");for(int k=0;k<17;k++)printf(" %u",g[k]);puts("");fflush(stdout);
   }
  }
  return;
 }
 int avail=0,must=0;
 for(int j=0;j<5;j++){if(need[j])avail|=1<<j;if(need[j]==len-i)must|=1<<j;}
 for(int b=avail;b;b=(b-1)&avail){
  if(pc(b)!=amt[i]||(b&must)!=must)continue;
  bool ok=true;V sub;
  for(int a:aut){int y=mp->aut[a][b];if(y<b){ok=false;break;}if(y==b)sub.push_back(a);}
  if(!ok)continue;
  for(int j=0;j<5;j++)if(b>>j&1)need[j]--,edge(g,u[i],12+j);
  attach(i+1,sub);
  for(int j=0;j<5;j++)if(b>>j&1)need[j]++,edge(g,u[i],12+j);
 }
}
int main(){
 set<G> graphs{G{}};make_marks();
 for(int n=1;n<12;n++){
  set<G> next;
  for(auto a:graphs){
   unsigned avail=0,small[4]{};
   for(int i=0;i<n;i++){int d=pc(a[i]);if(d<3)avail|=1u<<i;for(int k=d+1;k<=3;k++)small[k]|=1u<<i;}
   auto add=[&](unsigned m,int k){
    if((small[k]&~m)||(k && small[k-1]))return;
    for(unsigned z=m;z;z&=z-1)edge(a,lb(z),n);
    next.insert(Canon(a,n+1).best);
    for(unsigned z=m;z;z&=z-1)edge(a,lb(z),n);
   };
   add(0,0);
   for(unsigned i=avail;i;i&=i-1){unsigned x=i&-i;add(x,1);
    for(unsigned j=i-x;j;j&=j-1){unsigned y=j&-j;add(x|y,2);
     for(unsigned l=j-y;l;l&=l-1)add(x|y|(l&-l),3);
    }
   }
  }
  graphs.swap(next);printf("n=%d %zu\n",n+1,graphs.size());fflush(stdout);
 }
 int nc=0,excluded=0;
 for(const G &a:graphs){
  g=a;len=0;int d=0;
  for(int i=0;i<12;i++){
   int k=3-pc(g[i]);if(k){u[len]=i;amt[len++]=k;d+=k;}
  }
  if(d>10||pm(g,4095))continue;
  unsigned reach=0;for(int i=0;i<len;i++)reach|=1u<<u[i];
  for(unsigned front=reach;front;){unsigned next=0;for(;front;front&=front-1)next|=g[lb(front)];front=next&~reach;reach|=next;}
  if(reach!=4095)continue;
  nc++;Colour cs(g,12,12);
  if(!cs.dfs(0,0,12)){excluded++;continue;}
  for(Mark &m:marks)if(m.d==d){
   mp=&m;
   for(int j=0;j<5;j++){g[12+j]=m.g[j]<<12;need[j]=2-pc(m.g[j]);}
   V aut(m.aut.size());iota(aut.begin(),aut.end(),0);attach(0,aut);
   for(int j=0;j<5;j++)g[12+j]=0;
  }
 }
 printf("cores %d excluded %d\n",nc,excluded);
 for(int d=2;d<=10;d+=2)
  printf("d%d representatives %lld weighted %lld local-no4 %lld (%zu iso) local-impossible %lld (%zu iso)\n",d,trials[d],construction[d],nofour[d],unique4[d].size(),impossible[d],uniqueInf[d].size());
}
'''
with tempfile.TemporaryDirectory() as t:
    p=Path(t)
    (p/"run.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p/"run.cpp"),"-o",str(p/"run")],check=True)
    subprocess.run([str(p/"run")],check=True)
```
