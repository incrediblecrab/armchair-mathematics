```python
from itertools import combinations, permutations
import networkx as nx
import subprocess, tempfile, pathlib

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned long long;
int pc(int x){return __builtin_popcount((unsigned)x);}
int pop(U x){return __builtin_popcountll(x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
int h,Q[5],d[16],N[16],m,q,budget,cap_[2][3][32],aut[120][5],na;
bool cl[32];
struct Pair{int a,b,x,y,c;};
vector<Pair>P;
vector<int>picked;
long long prof[16],configs[16],rel[16],finished[16],partial[16],tested[16],hits;
U I[16];
int ord[16],s,T;
auto start=chrono::steady_clock::now();
bool expire(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>70;}
void build(const vector<Pair>&L,int extra=0){
 m=h;
 for(int i=0;i<h;i++)N[i]=Q[i];
 for(auto p:L){
  int i=m,j=m+1;m+=2;d[i]=p.x;d[j]=p.y;
  N[i]=p.a|(1<<j);N[j]=p.b|(1<<i);
  for(int z=0;z<h;z++){
   if(p.a>>z&1)N[z]|=1<<i;
   if(p.b>>z&1)N[z]|=1<<j;
  }
 }
 if(extra){
  N[m]=(1<<h)-1;d[m]=0;
  for(int z=0;z<h;z++)N[z]|=1<<m;
  m++;
 }
}
bool zeroP4(){
 int Z=0;for(int z=0;z<m;z++)if(!d[z])Z|=1<<z;
 for(int i=0;i<m;i++)if(Z>>i&1)
  for(int j=0;j<i;j++)if(Z&N[i]&(1<<j)){
   int l=Z&N[i]&~(1<<j),r=Z&N[j]&~(1<<i);
   if(l&&r&&pc(l|r)>1)return true;
  }
 return false;
}
// Keep u outsiders and omit u-4 clique vertices. In the retained
// complement only a subgraph of P4 is allowed, including for noninduced copies.
bool witness(int a,int b,bool exact){
 int all=(1<<m)-1,must=(a<0?0:1<<a)|(b<0?0:1<<b),opts=all^must;
 for(int v=opts;;v=(v-1)&opts){
  int V=v|must,r=pc(V)-4;
  if(r>=0&&(!exact||r<=s)){
   int ed2=0,base=0,two=0,lowSum=0,lowMax=0,dirty=0;bool ok=true;U cols=0;
   for(int z=V;z;z&=z-1){
    int i=ix(z),deg=pc(V&~N[i])-1-(b>=0&&(i==a||i==b));
    int low=max(0,(exact?pop(I[i]):d[i]-(b<0&&a==i))-r);
    if(deg+low>2){ok=false;break;}
    ed2+=deg;lowSum+=low;lowMax=max(lowMax,low);
    if(deg)base|=1<<i;
    if(deg==2)two|=1<<i;
    dirty+=(deg+low>0);
    if(ed2+2*lowSum>6||dirty+lowMax>4){ok=false;break;}
    if(exact)cols|=I[i];
   }
   int ed=ed2/2;
   if(ok&&!(ed==3&&pc(base)==3)){
    if(!exact)return true;
    int need=pop(cols)-r;
    if(need<=0)return true;
    if(need<=2&&ed+need<=3){
     int rows[64],l=0;
     for(U z=cols;z;z&=z-1){
      U bit=z&-z;int nb=0;
      for(int f=V;f;f&=f-1){int i=ix(f);if(I[i]&bit)nb|=1<<i;}
      if(pc(nb)<=2&&!(nb&two))rows[l++]=nb;
     }
     for(int i=0;i<l;i++){
      int x=rows[i];
      if(need==1){
       int e=ed+pc(x),n=1+pc(base|x);
       if(e<=3&&n<=4&&!(e==3&&n==3))return true;
      }else for(int j=0;j<i;j++){
       int y=rows[j],e=ed+pc(x)+pc(y),n=2+pc(base|x|y);
       if(!(x&y&base)&&e<=3&&n<=4&&!(e==3&&n==3))return true;
      }
     }
    }
   }
  }
  if(!v)break;
 }
 return false;
}
int w[1<<14];bool truncated;
void matrices(int lev,int width){
 if(expire()){truncated=true;return;}
 if(lev==m){
  if(width<4)return;
  s=width;tested[T]++;
  if(witness(-1,-1,true))return;
  for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(!(N[i]>>j&1)&&!witness(i,j,true))return;
  for(int i=0;i<m;i++)for(U z=I[i];z;z&=z-1){
   U bit=z&-z;I[i]^=bit;bool ok=witness(i,-1,true);I[i]^=bit;if(!ok)return;
  }
  hits++;
  printf("CANDIDATE h=%d t=%d s=%d outsideAdj:",h,T,s);
  for(int i=0;i<m;i++)printf(" %d",N[i]);
  printf(" missingCliqueMasks:");for(int i=0;i<m;i++)printf(" %llu",I[i]);puts("");fflush(stdout);
  return;
 }
 int i=ord[lev],ng=0;U groups[64]={};
 // Each previous row splits a twin class of already exposed columns.
 if(width)groups[ng++]=(1ULL<<width)-1;
 for(int y=0;y<lev;y++){
  int old=ng;
  for(int z=0;z<old;z++){
   U cut=groups[z]&I[ord[y]];
   if(cut&&cut!=groups[z]){groups[z]^=cut;groups[ng++]=cut;}
  }
 }
 auto add=[&](auto&&self,int g,int left,U mask)->void{
  if(truncated)return;
  if(g==ng){
   I[i]=mask|(((1ULL<<left)-1)<<width);
   for(int r=0;r<lev;r++){
    int j=ord[r];if(!(N[i]>>j&1)&&pop(I[i]|I[j])>w[N[i]&N[j]])return;
   }
   matrices(lev+1,width+left);return;
  }
  U bits=groups[g];
  for(int k=0;;k++){
   self(self,g+1,left-k,mask);
   if(k==left||!bits)break;
   U bit=bits&-bits;bits^=bit;mask|=bit;
  }
 };
 add(add,0,d[i],0);
}
void full3(){
 vector<Pair>L;for(int k:picked)L.push_back(P[k]);build(L);
 T=L.size();configs[T]++;
 for(int i=0;i<m;i++)if(pc(N[i])<d[i]+2||(!d[i]&&pc(N[i])==m-1))return;
 if(zeroP4())return;
 for(int i=0;i<m;i++)if(d[i]&&!witness(i,-1,false))return;
 for(int i=0;i<m;i++)for(int j=0;j<i;j++)if(!(N[i]>>j&1)&&!witness(i,j,false))return;
 rel[T]++;
 if(expire()){partial[T]++;return;}
 for(int z=1;z<(1<<m);z++){int i=ix(z);w[z]=max(w[z&(z-1)],1+w[z&N[i]]);}
 int sum=0;for(int i=0;i<m;i++){ord[i]=i;sum+=d[i];}
 if(sum>=63){puts("column representation overflow");exit(2);}
 sort(ord,ord+m,[](int a,int b){return d[a]>d[b];});
 truncated=false;matrices(0,0);
 if(truncated)partial[T]++;else finished[T]++;
}
bool compatible(const Pair&p,const Pair&r){
 for(auto [a,x]:{pair{p.a,p.x},pair{p.b,p.y}})
  for(auto [b,y]:{pair{r.a,r.x},pair{r.b,r.y}})
   if(cap_[0][0][a&b]<max(x,y))return false;
 return true;
}
void solve(){
 int lim=1<<h,H=lim-1;
 for(int n=0;n<na;n++)for(int i=0;i<h;i++){
  int z=d[aut[n][i]];if(z<d[i])return;if(z>d[i])break;
 }
 budget=(h+1)/2-q;for(int i=0;i<h;i++)budget+=d[i];
 int minT=(h==3?3:2);
 if(budget<2*minT)return;
 // cap_[j][p][M] is the largest clique size k using a clique of M
 // and p additional vertices, with every used exceptional row d_i<=k-j.
 for(int f=0;f<=1;f++)for(int p=0;p<=2;p++)for(int M=0;M<lim;M++){
  int k=pc(M)+p;bool ok=cl[M];
  for(int z=M;ok&&z;z&=z-1)ok=d[ix(z)]<=k-f;
  int best=ok?k:-1;
  for(int z=M;z;z&=z-1)best=max(best,cap_[f][p][M^(z&-z)]);
  cap_[f][p][M]=best;
 }
 Pair ideal={H,H,0,0,2*h};
 build({ideal,ideal});
 for(int i=0;i<h;i++){
  if(d[i]&&(cap_[1][2][Q[i]]<d[i]||!witness(i,-1,false)))return;
  for(int j=0;j<i;j++)if(!(Q[i]>>j&1))
   if(cap_[0][2][Q[i]&Q[j]]<max(d[i],d[j])||!witness(i,j,false))return;
 }
 P.clear();
 for(int a=1;a<lim;a++)for(int b=a;b<lim;b++){
  int X=min(pc(a)-1,cap_[0][0][a]),Y=min(pc(b)-1,cap_[0][0][b]);
  if(pc(a)+pc(b)-X-Y>budget-2*(minT-1))continue;
  for(int x=0;x<=X;x++)for(int y=(a==b?x:0);y<=Y;y++){
   int c=pc(a)+pc(b)-x-y;if(c>budget-2*(minT-1))continue;
   auto side=[&](int a,int b,int x,int y){
    auto bound=[&](int M,bool mate,int f){
     int k=cap_[f][0][M];
     if(mate){int l=cap_[f][1][M&b];if(y<=l-f)k=max(k,l);}
     return k;
    };
    if(x&&bound(a,true,1)<x)return false;
    for(int z=H^a;z;z&=z-1){int i=ix(z);
     if(bound(a&Q[i],b>>i&1,0)<max(x,d[i]))return false;
    }
    return true;
   };
   if(side(a,b,x,y)&&side(b,a,y,x))P.push_back({a,b,x,y,c});
  }
 }
 sort(P.begin(),P.end(),[](auto p,auto r){return p.c<r.c;});
 vector<signed char>valid(P.size(),-1);
 auto local=[&](int i){
  if(valid[i]>=0)return bool(valid[i]);
  auto p=P[i];build({p});bool ok=!zeroP4();
  if(ok){
   build({p,ideal});
   for(int a=h;a<h+2&&ok;a++){
    if(d[a]&&!witness(a,-1,false))ok=false;
    for(int j=0;j<h&&ok;j++)if(!(N[a]>>j&1)&&!witness(a,j,false))ok=false;
   }
  }
  valid[i]=ok;return ok;
 };
 int best=0;
 for(int i=0;i<(int)P.size();i++){
  int c=P[i].c;if(c*max(minT,best+1)>budget)break;
  if(!local(i))continue;
  for(int j=i;j<(int)P.size();j++){
   int c2=P[j].c,upper=1+(budget-c)/c2;
   if(upper<minT||upper<=best)break;
   if(!compatible(P[i],P[j])||!local(j))continue;
   build({P[i],P[j]});if(zeroP4())continue;
   // For an interpair addition, any vertices used from a third pair
   // miss both marked endpoints. Two such vertices would force C4 in
   // the complement, so a single optimistic vertex suffices.
   build({P[i],P[j]},1);bool ok=true;
   for(int a=h;a<h+2&&ok;a++)for(int b=h+2;b<h+4&&ok;b++)ok=witness(a,b,false);
   if(ok){best=upper;break;}
  }
 }
 if(best<minT)return;
 prof[best]++;
 if(h!=3)return;
 auto rec=[&](auto&&self,int first,int left)->void{
  int t=picked.size();if(t>=minT)full3();
  if(t==best)return;
  for(int i=first;i<(int)P.size();i++){
   int c=P[i].c;
   if(c*max(1,minT-t)>left)break;
   if(!local(i))continue;
   bool ok=true;for(int j:picked)if(!compatible(P[i],P[j])){ok=false;break;}
   if(!ok)continue;
   picked.push_back(i);self(self,i,left-c);picked.pop_back();
  }
 };
 rec(rec,0,budget);
}
void rows(int i){
 if(i==h){solve();return;}
 int mx=0;for(int z=Q[i];z;z=(z-1)&Q[i])if(cl[z])mx=max(mx,pc(z));
 for(d[i]=0;d[i]<=2+mx;d[i]++)rows(i+1);
}
int main(){
 int mask;
 while(scanf("%d%d",&h,&mask)==2){
  q=0;int b=0;fill(Q,Q+5,0);
  for(int i=0;i<h;i++)for(int j=i+1;j<h;j++,b++)if(mask>>b&1){Q[i]|=1<<j;Q[j]|=1<<i;q++;}
  cl[0]=true;
  for(int z=1;z<(1<<h);z++){int i=ix(z),v=z&(z-1);cl[z]=cl[v]&&!(v&~Q[i]);}
  int perm[5]={0,1,2,3,4};na=0;
  do{
   bool ok=true;
   for(int i=0;i<h;i++)for(int j=0;j<i;j++)if(((Q[i]>>j)^(Q[perm[i]]>>perm[j]))&1)ok=false;
   if(ok){copy(perm,perm+h,aut[na]);na++;}
  }while(next_permutation(perm,perm+h));
  rows(0);
 }
 for(int t=2;t<16;t++)if(prof[t]||configs[t])
  printf("t=%d profiles-with-this-upper-bound=%lld configs=%lld relaxed=%lld complete=%lld incomplete=%lld graphs-tested=%lld\n",
   t,prof[t],configs[t],rel[t],finished[t],partial[t],tested[t]);
 printf("hits=%lld done\n",hits);
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=str(pathlib.Path(td)/"test")
    subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    for h in (3,5):
        data="".join(f"{h} "+str(sum(1<<j for j,e in enumerate(combinations(range(h),2))
                                   if g.has_edge(*e)))+"\n" for g in nx.graph_atlas_g() if len(g)==h)
        print("defective spokes, h =",h,flush=True)
        subprocess.run([exe],input=data,text=True,check=True,timeout=140)
```
