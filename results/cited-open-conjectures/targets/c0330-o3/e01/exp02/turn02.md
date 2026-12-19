```python
from itertools import combinations
from collections import Counter
import networkx as nx
import subprocess, tempfile, pathlib

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
#include <map>
using namespace std;
using A=array<int,11>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int h,q,N[11],d[11],om[2048],D,price[528],capv[528][5],aa[528],bb[528],nt;
long long seen[4],pass[4]; map<pair<int,int>,long long> hist;
int md[4], picked[3]; long long width[4];
void check(int t){
 int m=h+2*t, lim=1<<m, all=lim-1;
 for(int i=0;i<h;i++) N[i]&=(1<<h)-1;
 for(int z=0;z<t;z++){
  int p=h+2*z,id=picked[z];
  N[p]=aa[id]|(1<<(p+1)); N[p+1]=bb[id]|(1<<p);
  for(int i=0;i<h;i++){
   if(aa[id]>>i&1) N[i]|=1<<p;
   if(bb[id]>>i&1) N[i]|=1<<(p+1);
  }
 }
 seen[t]++;
 // In a minimal counterexample no vertex is universal. A vertex of
 // degree s would have an s-clique as its neighborhood; all its
 // nonneighbors would see that entire clique, making it universal.
 for(int i=0;i<m;i++) if(pc(N[i])<d[i]+1) return;
 int zeros=0; for(int i=0;i<m;i++) if(!d[i]) zeros|=1<<i;
 // Four defect-free outsiders spanning a non-induced P4 already give H.
 for(int i=0;i<m;i++) if(zeros>>i&1)
  for(int j=i+1;j<m;j++) if((zeros&N[i])>>j&1){
   int l=zeros&N[i]&~(1<<j),r=zeros&N[j]&~(1<<i);
   if(l && r && pc(l|r)>=2) return;
  }
 for(int x=1;x<lim;x++){int bit=x&-x,i=__builtin_ctz(bit);
  om[x]=max(om[x^bit],1+om[x&N[i]]);}
 // For a missing spoke ci the outside members B of a common
 // s-clique must cover the lost clique slots. Every member of B
 // sees c, so misses strictly fewer than |B| clique vertices.
 for(int i=0;i<h;i++) if(d[i]){
  bool ok=false;
  for(int k=d[i];k<=om[N[i]] && !ok;k++){
   int u=N[i]; for(int j=0;j<h;j++) if(d[j]>=k) u&=~(1<<j);
   ok=om[u]>=k;
  }
  if(!ok)return;
 }
 for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(!(N[i]>>j&1)){
  int common=N[i]&N[j]; bool ok=false;
  for(int k=max(d[i],d[j]);k<=om[common]&&!ok;k++){
   int u=common;for(int z=0;z<h;z++)if(d[z]>k)u&=~(1<<z);
   ok=om[u]>=k;
  }
  if(!ok)return;
 }
 // Relaxed copy witness: keep u outsiders and omit u-4 original
 // clique vertices. The retained complement must fit inside a P4.
 // Try restoring no outside edge or exactly one required outside edge.
 // Missing spokes only change their own row by one.
 auto witness=[&](int a,int b){
  int mandatory=1<<a;if(b>=0)mandatory|=1<<b;
  int opt=all^mandatory;
  for(int v=opt;;v=(v-1)&opt){
   int U=v|mandatory,u=pc(U);
   if(u>=4){
    int edges2=0,dirty=0,excess=0; bool good=true;
    for(int z=U;z;z&=z-1){
     int i=__builtin_ctz(z);
     int deg=pc(U&~N[i])-1-((b>=0)&&(i==a||i==b));
     int rem=max(0,d[i]-(b<0&&i==a)-(u-4));
     if(deg+rem>2){good=false;break;}
     edges2+=deg;excess+=rem;dirty+=(deg+rem>0);
     if(edges2+2*excess>6||dirty>4){good=false;break;}
    }
    if(good && !(edges2==6 && dirty==3))return true;
   }
   if(!v)break;
  }
  return false;
 };
 for(int i=0;i<h;i++)if(d[i]&&!witness(i,-1))return;
 for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(!(N[i]>>j&1)&&!witness(i,j))return;
 pass[t]++;hist[{t,D}]++;md[t]=max(md[t],D);
}
void profiles(int i){
 if(i<h){
  int ne=N[i]&((1<<h)-1), maxd=pc(ne)+2;
  for(d[i]=0;d[i]<=maxd;d[i]++){D+=d[i];profiles(i+1);D-=d[i];}
  return;
 }
 if(D<4)return;
 int budget=D+(h+1)/2-q;
 if(budget<1)return;
 int base=(1<<h)-1;
 for(int a=0;a<h;a++)for(int b=0;b<a;b++)if(!(N[a]>>b&1))
  if(max(d[a],d[b])>2+om[N[a]&N[b]&base])return;
 vector<int> ids;
 for(int z=0;z<nt;z++){
  if(price[z]>budget)break;
  bool ok=true;for(int j=0;j<h;j++)if(d[j]>capv[z][j])ok=false;
  if(ok)ids.push_back(z);
 }
 if(ids.empty())return;
 auto rec=[&](auto &&self,int t,int first,int left)->void{
  for(int j=first;j<(int)ids.size();j++){
   int z=ids[j];if(price[z]>left)break;
   picked[t]=z;check(t+1);
   if(t+1<3)self(self,t+1,j,left-price[z]);
   else if(left-price[z]>=price[z]){puts("unexpected t>=4");exit(2);}
  }
 };
 rec(rec,0,0,budget);
}
int main(){
 int mask;
 while(scanf("%d%d",&h,&mask)==2){
  q=0;fill(N,N+11,0);fill(d,d+11,0);int p=0;
  for(int i=0;i<h;i++)for(int j=i+1;j<h;j++,p++)if(mask>>p&1){N[i]|=1<<j;N[j]|=1<<i;q++;}
  int lim=1<<h;
  for(int x=1;x<lim;x++){int b=x&-x;om[x]=max(om[x^b],1+om[x&N[__builtin_ctz(b)]]);}
  vector<array<int,3>> ty;
  for(int a=0;a<lim;a++)for(int b=a;b<lim;b++)ty.push_back({pc(a)+pc(b),a,b});
  sort(ty.begin(),ty.end());nt=ty.size();
  for(int z=0;z<nt;z++){
   auto [cost,a,b]=ty[z];aa[z]=a;bb[z]=b;price[z]=cost;
   auto cap=[&](int a,int b,int i){return (a>>i&1)?99:max(om[a&N[i]],(b>>i&1)?1+om[a&b&N[i]]:0);};
   for(int i=0;i<h;i++)capv[z][i]=min(cap(a,b,i),cap(b,a,i));
  }
  D=0;profiles(0);
 }
 for(int t=1;t<=3;t++)printf("t=%d preliminary=%lld witness-relaxation=%lld maxD=%d\n",t,seen[t],pass[t],md[t]);
 for(auto [k,v]:hist)printf("(t,D)=(%d,%d) profiles=%lld\n",k.first,k.second,v);
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=str(pathlib.Path(td)/"test")
    subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-o",exe],input=src,text=True,check=True)
    for h in (5,3):
        data=""
        for g in nx.graph_atlas_g():
            if len(g)==h:
                mask=sum(1<<i for i,e in enumerate(combinations(range(h),2)) if g.has_edge(*e))
                data+=f"{h} {mask}\n"
        print("fully joined h =",h,flush=True)
        subprocess.run([exe],input=data,text=True,check=True)
```
