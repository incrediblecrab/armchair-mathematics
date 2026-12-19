```python
import tempfile, subprocess, shutil
from pathlib import Path

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using M=unsigned;
using V=vector<int>;
int pc(M m){return __builtin_popcount(m);}
#define EACH(i,m) for(M _##i=(m),i;_##i&&((i=__builtin_ctz(_##i)),true);_##i&=_##i-1)
struct G{
 int n=0; M a[24]={};
 void edge(int x,int y){a[x]|=1u<<y;a[y]|=1u<<x;}
 void add(M t){int j=n++;EACH(i,t)edge(i,j);}
 bool path(int i,M av,int l,int *p)const{
  *p=i;if(!l)return true;
  EACH(j,a[i]&av)if(path(j,av&~a[i],l-1,p+1))return true;
  return false;
 }
 bool p6(int*p)const{
  for(int i=0;i<n;i++)if(path(i,((1u<<n)-1)^(1u<<i),5,p))return true;
  return false;
 }
 bool p6()const{int p[6];return p6(p);}
};
int c,C,tr[12][64],rel[64][64],crossrel[64][64];
G cycle;
int erosion[64];
G side(const V&v){
 G q=cycle;int i=0;for(int t:v){
  M m=t;for(int j=0;j<i;j++)if(rel[t][v[j]]==2)m|=1u<<(c+j);
  q.add(m);i++;
 }q.add(((1u<<i)-1)<<c);return q;
}
// States W are winning robber starts before a cop move. An undominated
// non-cycle exit is an immediate loss in this restricted game.
bool entry(const G&q){
 int n=q.n,r0=n-1; M N[24],W[24][24],Z[24][24],U[24][24],esc[24][24];
 for(int i=0;i<n;i++)N[i]=q.a[i]|1u<<i;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  M m=N[i]|N[j];W[i][j]=m&C;M z=0;
  for(int r=0;r<c;r++)if(!(q.a[r]&~C&~m))z|=1u<<r;
  esc[i][j]=z;
 }
 for(;;){
  if(W[r0][r0]==(M)C)return true;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)Z[i][j]=erosion[W[i][j]]&esc[i][j];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++){M z=0;EACH(k,N[i])z|=Z[k][j];U[i][j]=z;}
  bool ch=false;
  for(int i=0;i<n;i++)for(int j=i;j<n;j++){
   M z=W[i][j];EACH(k,N[j])z|=U[i][k];if(z!=W[i][j])ch=true;W[i][j]=W[j][i]=z;
  }if(!ch)return false;
 }
}
struct One{
 int np,cap;V ts,x;int deg[8]={},d[8]={};vector<V> last;
 void gen(int lo){
  int n=x.size();
  if(n==np){
   if(!x.back())return;
   int f[64]={};for(int t:x)f[t]++;
   for(int a=1;a<2*c;a++)for(int t=0;t<=C;t++)
    if(f[t]!=f[tr[a][t]]){if(f[t]<f[tr[a][t]])return;break;}
   if(!entry(side(x)))last.push_back(x);return;
  }
  for(int j=lo;j<(int)ts.size();j++){
   int m=ts[j],z=1+pc(m);bool ok=true;
   EACH(v,m)if(3+d[v]>unsigned(cap))ok=false;
   for(int i=0;i<n;i++){
    int e=rel[x[i]][m];if(!e)ok=false;
    if(e==2){z++;if(deg[i]>=cap)ok=false;}
   }
   if(!ok||z>cap)continue;
   for(int i=0;i<n;i++)deg[i]+=rel[x[i]][m]==2;
   EACH(v,m)d[v]++;deg[n]=z;x.push_back(m);gen(j);x.pop_back();
   for(int i=0;i<n;i++)deg[i]-=rel[x[i]][m]==2;
   EACH(v,m)d[v]--;
  }
 }
 vector<V> run(int p,int k,const V&legal){
  np=p;cap=k;ts=legal;gen(0);return last;
 }
};
V image(V x,int a){for(int&t:x)t=tr[a][t];sort(x.begin(),x.end());return x;}
int g,h,w,shared; M H;
bool capok(const G&q){
 for(int i=0;i<q.n;i++)if(pc(q.a[i])>7||((H>>i&1)&&pc(q.a[i]&H)>6))return false;
 return true;
}
bool enter3(const G&q){
 static M W[24][24][24],Z[24][24][24],U[24][24][24],Y[24][24][24],esc[24][24][24];
 int n=q.n;M N[24];
 for(int i=0;i<n;i++)N[i]=q.a[i]|1u<<i;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
  M m=N[i]|N[j]|N[k];W[i][j][k]=m&C;M z=0;
  for(int r=0;r<c;r++)if(!(q.a[r]&~C&~m))z|=1u<<r;
  esc[i][j][k]=z;
 }
 for(;;){
  for(int i=0;i<n;i++)if(W[g][h][i]==(M)C)return true;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)Z[i][j][k]=esc[i][j][k]&erosion[W[i][j][k]];
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
   M z=0;EACH(t,N[i])z|=Z[t][j][k];U[i][j][k]=z;
  }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
   M z=0;EACH(t,N[j])z|=U[i][t][k];Y[i][j][k]=z;
  }
  bool ch=false;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){
   M z=W[i][j][k];EACH(t,N[k])z|=Y[i][j][t][0+k-k]; 
   if(z!=W[i][j][k])ch=true;W[i][j][k]=z;
  }if(!ch)return false;
 }
}
long long nodes,freeleaves;
bool complete(G q,G opt){
 nodes++;
 int p[6];
 if(!q.p6(p)){freeleaves++;return !enter3(q);}
 for(int i=0;i<6;i++)for(int j=i+2;j<6;j++){
  int x=p[i],y=p[j];if(!(opt.a[x]>>y&1))continue;
  opt.a[x]^=1u<<y;opt.a[y]^=1u<<x;
  G q1=q;q1.edge(x,y);
  if(capok(q1)&&complete(q1,opt))return true;
 }
 return false;
}
void paired(const vector<V>&As,const vector<V>&Bs,int sh){
 shared=sh;g=c;h=c+1;w=c+2;
 long long aligned=0,pairs=0,ws=0,left=0;nodes=freeleaves=0;
 for(const V&b:Bs){
  set<V> AA;V stab;
  for(int a=0;a<2*c;a++)if(image(b,a)==b)stab.push_back(a);
  for(auto&v:As)for(int a=0;a<2*c;a++)AA.insert(image(v,a));
  for(auto&a:AA){
   bool minimal=true;for(int s:stab)if(image(a,s)<a)minimal=false;
   if(!minimal)continue;aligned++;
   G q=cycle;q.add(0);q.add(0);if(sh)q.add((1u<<g)|(1u<<h));
   G opt;int a0=q.n,b0=a0+a.size();H=C|(1u<<h);
   bool bad=false;
   for(int i=0;i<(int)a.size()+(int)b.size();i++){
    bool A=i<(int)a.size();int t=A?a[i]:b[i-a.size()];
    int v=q.n;q.add(t|1u<<(A?g:h));if(!A)H|=1u<<v;
    for(int u=a0;u<v;u++){
     bool priorA=u<b0;int t0=priorA?a[u-a0]:b[u-b0];
     int e=priorA==A?rel[t0][t]:crossrel[t0][t];
     if(!e)bad=true;
     if(e==2)q.edge(u,v);if(e==3)opt.edge(u,v);
    }
    if(sh)opt.edge(w,v);
   }
   if(bad||!capok(q))continue;pairs++;
   for(int m=0;m<=(sh?C-1:0);m++){
    G q1=q;if(sh){
     if(pc(m)>5)continue;EACH(i,m)q1.edge(i,w);
     // If a nonneighbor of w cuts an edge of D-N(w), the root path gives P6.
     for(int i=a0;i<q1.n;i++){
      M t=q1.a[i]&C&~m;bool forced=false;
      EACH(x,t)if(cycle.a[x]&~m&~t)forced=true;
      if(forced)q1.edge(i,w);
     }
    }
    if(!capok(q1))continue;
    G o=opt;for(int i=0;i<q1.n;i++)o.a[i]&=~q1.a[i];
    ws++;if(complete(q1,o)){
      left++;
      if(left<=4){printf("projection survivor C%d shared%d w%d A",c,sh,m);for(int t:a)printf(" %d",t);printf(" B");for(int t:b)printf(" %d",t);puts("");}
    }
   }
  }
 }
 printf("C%d shared=%d nonempty side orbits A/B=%zu/%zu aligned-pair-orbits=%lld pass-forced-degrees=%lld w-layouts-tested=%lld search-nodes=%lld P6free-leaves=%lld surviving-projections=%lld\n",
 c,sh,As.size(),Bs.size(),aligned,pairs,ws,nodes,freeleaves,left);fflush(stdout);
}
int main(){
 for(c=4;c<=6;c++){
  cycle=G();cycle.n=c;C=(1<<c)-1;for(int i=0;i<c;i++)cycle.edge(i,(i+1)%c);
  V legal;
  for(int t=0;t<C;t++){G q=cycle;q.add(t);q.add(1u<<c);if(!q.p6())legal.push_back(t);}
  for(int t=0;t<=C;t++){
   int z=0;for(int r=0;r<c;r++)if(!((cycle.a[r]|1u<<r)&~t))z|=1u<<r;erosion[t]=z;
   for(int a=0;a<2*c;a++){int u=0;EACH(j,t)u|=1<<((a%c+(a<c?int(j):c-int(j)))%c);tr[a][t]=u;}
  }
  for(int t:legal)for(int u:legal){
   int r=0,s=0;for(int e=0;e<2;e++){
    G q=cycle;q.add(t);q.add(u|(e<<c));G p=q;q.add(3u<<c);if(!q.p6())r|=1<<e;
    p.add(1u<<c);p.add(2u<<c);if(!p.p6())s|=1<<e;
   }rel[t][u]=r;crossrel[t][u]=s;
  }
  auto b=One().run(6,6,legal);
  for(int sh:{1,0})paired(One().run(7-sh,7,legal),b,sh);
 }
}
'''
src=src.replace("Y[i][j][t][0+k-k]", "Y[i][j][t]")
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"test.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","test.cpp","-o","test"],cwd=p,check=True)
    try:
        subprocess.run(["./test"],cwd=p,timeout=269,check=True)
    except subprocess.TimeoutExpired:
        print("Only fully printed rows are complete.")
```
