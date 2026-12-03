```python
from itertools import combinations
import networkx as nx
import subprocess, tempfile, pathlib

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
int pc(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
int h,q,Q[5],N[11],d[11],D,w[2048],wq[32],nt,capv[528][5],A[528],B[528],cost[528],pick[3];
int I[11],order_[5],m,t,s,limit,all,upperS;
long long prelim[4],relax_[4],nodes,complete[4],tested[4],hits[4],skipped[4];
map<pair<int,int>,long long> hist;
const long long quota=3500000;
void omega(int *W,const int *G,int size){
 for(int x=1;x<(1<<size);x++){int b=x&-x;W[x]=max(W[x^b],1+W[x&G[ix(b)]]);}
}
// E(G) on U is given by N, except for possibly restoring one outside edge.
// In exact mode I gives the missing clique neighbors AFTER any spoke restoration.
bool witness(int a,int b,bool exact){
 int must=(a<0?0:1<<a)|(b<0?0:1<<b),opts=all^must;
 for(int v=opts;;v=(v-1)&opts){
  int U=v|must,u=pc(U),r=u-4;
  if(r>=0 && (!exact||r<=s)){
   int ed2=0,support=0,twos=0,forced=0,unionI=0,minCols=0;
   bool good=true;
   for(int z=U;z;z&=z-1){
    int i=ix(z),deg=pc(U&~N[i])-1-(b>=0&&(i==a||i==b));
    int low=max(0,(exact?pc(I[i]):d[i]-(b<0&&a==i))-r);
    if(deg+low>2){good=false;break;}
    ed2+=deg;forced+=low;minCols=max(minCols,low);
    if(deg) support|=1<<i;
    if(deg==2)twos|=1<<i;
    if(exact)unionI|=I[i];
   }
   int ed=ed2/2;
   if(good && ed+forced<=3 && pc(support)+minCols<=4 && !(ed==3&&pc(support)==3)){
    if(!exact){
     int absent=0;for(int z=all^U;z;z&=z-1)absent+=d[ix(z)];
     // Every original clique vertex has some defect. Its first defect
     // is outside U, in an omitted column, restored, or a retained edge.
     int bound=absent+r+3-ed+(a>=0&&b<0);
     if(bound>=4)return true;
    }else{
     int need=pc(unionI)-r;
     if(need<=0)return true;
     if(need<=2 && ed+need<=3){
      int masks[30],l=0;
      for(int z=unionI;z;z&=z-1){
       int bit=z&-z,nb=0;
       for(int f=U;f;f&=f-1){int i=ix(f);if(I[i]&bit)nb|=1<<i;}
       if(!(nb&twos)&&pc(nb)<=2)masks[l++]=nb;
      }
      for(int i=0;i<l;i++){
       int x=masks[i];
       if(need==1){
        int edges=ed+pc(x),verts=1+pc(support|x);
        if(edges<=3&&verts<=4&&!(edges==3&&verts==3))return true;
       }else for(int j=0;j<i;j++){
        int y=masks[j],edges=ed+pc(x)+pc(y),verts=2+pc(support|x|y);
        if(!(x&y&support)&&edges<=3&&verts<=4&&!(edges==3&&verts==3))return true;
       }
      }
     }
    }
   }
  }
  if(!v)break;
 }
 return false;
}
void exactTest(){
 tested[t]++;
 if(witness(-1,-1,true))return;
 for(int i=0;i<m;i++)for(int j=0;j<i;j++)
  if(!(N[i]>>j&1)&&!witness(i,j,true))return;
 for(int i=0;i<h;i++)for(int z=I[i];z;z&=z-1){
  int bit=z&-z;I[i]^=bit;bool ok=witness(i,-1,true);I[i]^=bit;if(!ok)return;
 }
 hits[t]++;
 printf("HIT s=%d h=%d t=%d outsideAdj=",s,h,t);
 for(int i=0;i<m;i++)printf(" %d",N[i]);
 printf(" missingCliqueMasks=");for(int i=0;i<m;i++)printf(" %d",I[i]);puts("");fflush(stdout);
}
void incidence(int depth,int width){
 if(nodes>=quota)return;
 nodes++;
 if(depth==h){
  if(width>=4){s=width;exactTest();}return;
 }
 int i=order_[depth],groups[32]={},ng=0;
 for(int j=0;j<width;j++){
  int sig=0;for(int a=0;a<depth;a++)if(I[order_[a]]>>j&1)sig|=1<<a;
  groups[sig]|=1<<j;
 }
 for(int z=0;z<(1<<depth);z++)if(groups[z])groups[ng++]=groups[z];
 auto choose=[&](auto&&self,int g,int left,int mask)->void{
  if(nodes>=quota)return;
  if(g==ng){
   if(width+left>upperS)return;
   I[i]=mask|(((1<<left)-1)<<width);
   for(int a=0;a<depth;a++){int j=order_[a];
    if(!(N[i]>>j&1)&&pc(I[i]|I[j])>w[N[i]&N[j]])return;
   }
   incidence(depth+1,width+left);return;
  }
  int bits=groups[g];
  for(int n=0;;n++){
   self(self,g+1,left-n,mask);
   if(!bits||n==left)break;
   int bit=bits&-bits;mask|=bit;bits^=bit;
  }
 };
 choose(choose,0,d[i],0);
}
void check(int T){
 t=T;m=h+2*t;all=(1<<m)-1;
 for(int i=0;i<h;i++)N[i]=Q[i];
 for(int j=0;j<t;j++){
  int p=h+2*j,a=A[pick[j]],b=B[pick[j]];
  N[p]=a|(1<<(p+1));N[p+1]=b|(1<<p);
  for(int i=0;i<h;i++){if(a>>i&1)N[i]|=1<<p;if(b>>i&1)N[i]|=1<<(p+1);}
 }
 prelim[t]++;
 // Degree s would force its s neighbors all to be universal.
 for(int i=0;i<m;i++)if(pc(N[i])<=d[i])return;
 int zeros=0;for(int i=0;i<m;i++)if(!d[i])zeros|=1<<i;
 for(int i=0;i<m;i++)if(zeros>>i&1)for(int j=0;j<i;j++)if(zeros&N[i]&(1<<j)){
  int a=zeros&N[i]&~(1<<j),b=zeros&N[j]&~(1<<i);
  if(a&&b&&pc(a|b)>=2)return;
 }
 omega(w,N,m);
 for(int i=0;i<m;i++)if(d[i]){
  bool ok=false;
  for(int k=d[i];k<=w[N[i]]&&!ok;k++){
   int u=N[i];for(int j=0;j<h;j++)if(d[j]>=k)u&=~(1<<j);
   ok=w[u]>=k;
  }
  if(!ok||!witness(i,-1,false))return;
 }
 for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(!(N[i]>>j&1)){
  int common=N[i]&N[j];bool ok=false;
  for(int k=max(d[i],d[j]);k<=w[common]&&!ok;k++){
   int u=common;for(int z=0;z<h;z++)if(d[z]>k)u&=~(1<<z);
   ok=w[u]>=k;
  }
  if(!ok||!witness(i,j,false))return;
 }
 relax_[t]++;hist[{t,D}]++;
 if(nodes>=quota){skipped[t]++;return;}
 upperS=D;
 for(int j=0;j<h;j++)order_[j]=j;
 sort(order_,order_+h,[](int a,int b){return d[a]>d[b];});
 incidence(0,0);
 if(nodes<quota)complete[t]++;else skipped[t]++;
}
void profile(int i){
 if(i<h){
  // Use clique number, NOT degree: a common clique uses at most two
  // matched endpoints and a clique in the exceptional neighborhood.
  for(d[i]=0;d[i]<=2+wq[Q[i]];d[i]++){D+=d[i];profile(i+1);D-=d[i];}
  return;
 }
 if(D<4)return;
 for(int a=0;a<h;a++)for(int b=0;b<a;b++)if(!(Q[a]>>b&1))
  if(max(d[a],d[b])>2+wq[Q[a]&Q[b]])return;
 int budget=D+(h+1)/2-q;
 vector<int> ids;
 for(int z=0;z<nt && cost[z]<=budget;z++){
  bool ok=true;for(int j=0;j<h;j++)if(d[j]>capv[z][j])ok=false;
  if(ok)ids.push_back(z);
 }
 auto rec=[&](auto&&self,int lev,int first,int left)->void{
  for(int j=first;j<(int)ids.size();j++){
   int z=ids[j];if(cost[z]>left)break;
   if(lev>=3){puts("ERROR fourth pair survived");exit(2);}
   pick[lev]=z;
   if(h+2*(lev+1)>5)check(lev+1);
   self(self,lev+1,j,left-cost[z]);
  }
 };
 rec(rec,0,0,budget);
}
int main(){
 int mask;
 while(scanf("%d%d",&h,&mask)==2){
  fill(Q,Q+5,0);fill(d,d+11,0);fill(I,I+11,0);q=0;int p=0;
  for(int i=0;i<h;i++)for(int j=i+1;j<h;j++,p++)if(mask>>p&1){Q[i]|=1<<j;Q[j]|=1<<i;q++;}
  omega(wq,Q,h);int lim=1<<h;
  vector<array<int,3>> ty;
  for(int a=0;a<lim;a++)for(int b=a;b<lim;b++)ty.push_back({pc(a)+pc(b),a,b});
  sort(ty.begin(),ty.end());nt=ty.size();
  for(int z=0;z<nt;z++){
   auto [c,a,b]=ty[z];A[z]=a;B[z]=b;cost[z]=c;
   auto cap=[&](int a,int b,int i){return (a>>i&1)?99:max(wq[a&Q[i]],(b>>i&1)?1+wq[a&b&Q[i]]:0);};
   for(int i=0;i<h;i++)capv[z][i]=min(cap(a,b,i),cap(b,a,i));
  }
  D=0;profile(0);
 }
 for(int j=1;j<=3;j++)printf("t=%d pre=%lld relaxed=%lld incidence-complete=%lld incomplete=%lld graphs-tested=%lld strict-saturated=%lld\n",
 j,prelim[j],relax_[j],complete[j],skipped[j],tested[j],hits[j]);
 printf("incidence recursion nodes %lld\n",nodes);
 for(auto [k,v]:hist)printf("relaxed (t,D)=(%d,%d) %lld\n",k.first,k.second,v);
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=str(pathlib.Path(td)/"test")
    subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    for h in (5,3):
        data=""
        for g in nx.graph_atlas_g():
            if len(g)==h:
                mask=sum(1<<i for i,e in enumerate(combinations(range(h),2)) if g.has_edge(*e))
                data+=f"{h} {mask}\n"
        print("fully joined h =",h,flush=True)
        subprocess.run([exe],input=data,text=True,check=True,timeout=140)
```
