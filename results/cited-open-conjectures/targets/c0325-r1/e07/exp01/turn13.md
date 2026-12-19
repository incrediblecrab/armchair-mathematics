```python
from pathlib import Path
import tempfile, subprocess

# (1,8,10), six red points on a line L through p. Name the two
# remaining reds A,B. Test the case where AB meets L at an unmarked
# point. Take AB as infinity, A,B as the coordinate directions, L as
# y=x. There is one blue T on AB; the other nine blues are finite.
# T has finite slope s != 0,1. Every finite blue (x,y) projects along
# slope s to a mark (d,d), with d one of the six reds or p.
#
# Each of the six red levels occurs once in each coordinate. The other
# three entries have multiplicities (3) or (2,1): unsafety of A,B
# requires a repeated level on each axis. A finite blue needs x or y
# to be a red level, to own a red pair. A non-axis finite-blue pair
# must meet L in a finite mark; its direction cannot be that of L.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
struct V{int x,y,d;};
int K,p,M,X[12],Y[12],mult[12],ord[10],mode,ss,os;
int opts[1331][1331]; // entry indexed by (x,y,d), stores possible diagonal marks
int pairmarks[121][121];
int dom[11][160],nd[11], chosen[10],freeY[11];
U layouts=0,orbits=0,calls=0,leaves=0,passed=0,weighted=0;
int printed=0;
int sign(int t){return (t>0)-(t<0);}
int step(int t,int u,int j){return (t>j)-(u>j);}
int code(int x,int y,int d){return (x*K+y)*K+d;}
V dec(int t){return {t/K/K,(t/K)%K,t%K};}
bool possible(int x,int y,int u,int v,int d){
 if(x==d||y==d||u==d||v==d)return false;
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++)for(int j=i;j<K-1;j++){
  int z=step(x,d,i)*step(v,d,j)-step(y,d,i)*step(u,d,j);
  if(i!=j)z+=step(x,d,j)*step(v,d,i)-step(y,d,j)*step(u,d,i);
  pos|=z>0;neg|=z<0;
  if(pos&&neg)return true;
 }
 return !pos&&!neg;
}
void init(){
 for(int a=0;a<K*K;a++)for(int b=0;b<K*K;b++){
  int x=a/K,y=a%K,u=b/K,v=b%K,mask=0;
  if(x!=y&&u!=v&&x!=u&&y!=v){
   for(int d=0;d<K;d++)if(possible(x,y,u,v,d))mask|=1<<d;
  }
  pairmarks[a][b]=mask;
  for(int d=0;d<K;d++)for(int e=0;e<K;e++){
   int good=0;
   if(d==e)good=mask&(1<<d);
   else for(int t=mask;t;t&=t-1){
    int w=__builtin_ctz((unsigned)t);
    int l=sign(u-x)*sign(w-x),r=sign(u-x)*sign(w-u);
    if(l*sign(d-w)==sign(d-e)&&r*sign(e-w)==sign(d-e))good|=1<<w;
   }
   opts[a*K+d][b*K+e]=good;
  }
 }
}
bool compatible(int a,int b){
 V A=dec(a),B=dec(b);
 if(A.x==B.x)return A.y!=B.y&&sign(A.d-B.d)==sign(A.y-B.y)*os;
 if(A.y==B.y)return sign(A.d-B.d)==-ss*sign(A.x-B.x)*os;
 return (opts[a][b]&M)!=0;
}
// Strict cyclic order of the pencil at A: the determinant sign of
// B-A,C-A when their two finite diagonal owners are v,w.
bool detok(V A,V B,V C,int expected){
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++)for(int j=i;j<K-1;j++){
  int z=step(B.x,A.x,i)*step(C.y,A.y,j)-step(B.y,A.y,i)*step(C.x,A.x,j);
  if(i!=j)z+=step(B.x,A.x,j)*step(C.y,A.y,i)-step(B.y,A.y,j)*step(C.x,A.x,i);
  pos|=z>0;neg|=z<0;
 }
 return pos==neg||expected==(pos?1:-1);
}
bool pencil(int h){
 V A=dec(chosen[h]);int ds[9],pt[9],n=0,ab[9][9][11]{};
 for(int i=0;i<9;i++){
  V B=dec(chosen[i]);if(A.x!=B.x&&A.y!=B.y){pt[n]=i;ds[n++]=opts[chosen[h]][chosen[i]]&M;}
 }
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  V B=dec(chosen[pt[i]]),C=dec(chosen[pt[j]]);
  bool sig[3];for(int s=-1;s<=1;s++)sig[s+1]=detok(A,B,C,s);
  for(int a=ds[i];a;a&=a-1)for(int b=ds[j];b;b&=b-1){
   int v=__builtin_ctz((unsigned)a),w=__builtin_ctz((unsigned)b);
   int sc=sign(w-v)*sign(A.y-A.x)*sign(B.x-A.x)*sign(v-A.x)*sign(C.x-A.x)*sign(w-A.x);
   if(sig[sc+1]){ab[i][j][v]|=1<<w;ab[j][i][w]|=1<<v;}
  }
 }
 auto dfs=[&](auto&&self,int used)->bool{
  if(used==(1<<n)-1)return true;int i=-1;
  for(int j=0;j<n;j++)if(!(used>>j&1)&&(i<0||__builtin_popcount(ds[j])<__builtin_popcount(ds[i])))i=j;
  for(int a=ds[i];a;a&=a-1){
   int w=__builtin_ctz((unsigned)a),saved[9];copy(ds,ds+n,saved);bool ok=true;
   for(int j=0;j<n;j++)if(i!=j&&!(used>>j&1)&&!(ds[j]&=ab[i][j][w]))ok=false;
   if(ok&&self(self,used|(1<<i)))return true;
   copy(saved,saved+n,ds);
  }
  return false;
 };
 return dfs(dfs,0);
}
void dfs(int i,int weight){
 calls++;
 if(i==9){
  leaves++;
  int used=0;for(int a=0;a<9;a++){
   used|=1<<dec(chosen[a]).d;
   for(int b=0;b<a;b++)used|=opts[chosen[a]][chosen[b]]&M;
  }
  if(((used|(1<<p))&M)!=M)return;
  for(int h=0;h<9;h++)if(!pencil(h))return;
  passed++;weighted+=weight;
  if(printed++<8){
   printf("survivor K=%d M=%d p=%d regime=%d orbit=%d (x,y,d):",K,M,p,mode,weight);
   for(int a=0;a<9;a++){auto t=dec(chosen[a]);printf(" %d,%d,%d",t.x,t.y,t.d);}puts("");fflush(stdout);
  }
  return;
 }
 int x=ord[i],last=i&&ord[i-1]==x?dec(chosen[i-1]).y:-1;
 for(int j=0;j<nd[x];j++){
  int a=dom[x][j],y=(a/K)%K;if(y<=last||!freeY[y])continue;
  bool ok=true;for(int b=0;b<i;b++)if(!compatible(a,chosen[b])){ok=false;break;}
  if(!ok)continue;
  freeY[y]--;chosen[i]=a;dfs(i+1,weight);freeY[y]++;
 }
}
void run(int weight){
 for(mode=0;mode<3;mode++){
  ss=mode==0?-1:1;os=mode==2?-1:1;
  vector<int> xs;
  bool ok=true;
  for(int i=0;i<K;i++){
   nd[i]=0;freeY[i]=Y[i];
   if(!X[i])continue;
   xs.push_back(i);int possibleY=0;
   for(int j=0;j<K;j++)if(i!=j&&Y[j]&&(((1<<i)|(1<<j))&M)){
    for(int t=M;t;t&=t-1){int d=__builtin_ctz((unsigned)t);
     if(sign(d-j)*sign(d-i)==ss&&sign(j-i)*sign(d-i)==os){
      dom[i][nd[i]++]=code(i,j,d);possibleY|=1<<j;
     }
    }
   }
   if(__builtin_popcount(possibleY)<X[i])ok=false;
  }
  if(!ok)continue;
  sort(xs.begin(),xs.end(),[](int a,int b){return make_pair(nd[a]/X[a],-X[a])<make_pair(nd[b]/X[b],-X[b]);});
  int t=0;for(int x:xs)for(int h=0;h<X[x];h++)ord[t++]=x;assert(t==9);
  dfs(0,weight);
 }
}
using Key=array<int,35>;
Key key(int rev,int tr){
 Key z{};z[0]=rev?K-1-p:p;
 for(int i=0;i<K;i++){
  int j=rev?K-1-i:i;z[1+i]=(M>>j)&1;z[12+i]=tr?Y[j]:X[j];z[23+i]=tr?X[j]:Y[j];
 }return z;
}
int main(){
 for(K=8;K<=11;K++){
  init();int mask=(1<<K)-1;
  for(M=0;M<=mask;M++)if(__builtin_popcount((unsigned)M)==7){
   vector<V> extra;
   for(int x=0;x<K;x++)if(!(M>>x&1)){
    extra.push_back({x,x,0});
    for(int y=0;y<K;y++)if(y!=x&&!(M>>y&1))extra.push_back({x,y,0});
   }
   for(auto a:extra)for(auto b:extra){
    int used=M|(1<<a.x)|(1<<a.y)|(1<<b.x)|(1<<b.y);if(used!=mask)continue;
    for(p=0;p<K;p++)if(M>>p&1){
     for(int i=0;i<K;i++)X[i]=Y[i]=i!=p&&((M>>i)&1);
     X[a.x]+=2;X[a.y]++;Y[b.x]+=2;Y[b.y]++;
     layouts++;
     vector<Key> orb;
     for(int r=0;r<2;r++)for(int t=0;t<2;t++)orb.push_back(key(r,t));
     sort(orb.begin(),orb.end());if(orb[0]!=key(0,0))continue;
     int weight=unique(orb.begin(),orb.end())-orb.begin();orbits++;
     run(weight);
    }
   }
  }
  printf("through K=%d layouts=%llu orbit-reps=%llu search nodes=%llu projection assignments=%llu pencil+unsafety-union survivors=%llu weighted=%llu\n",
         K,(unsigned long long)layouts,(unsigned long long)orbits,(unsigned long long)calls,
         (unsigned long long)leaves,(unsigned long long)passed,(unsigned long long)weighted);fflush(stdout);
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    srcfile=Path(d)/'grid.cpp';exe=Path(d)/'grid'
    srcfile.write_text(src)
    subprocess.run(['g++','-std=c++17','-O3',str(srcfile),'-o',str(exe)],check=True)
    subprocess.run([str(exe)],check=True)
```
