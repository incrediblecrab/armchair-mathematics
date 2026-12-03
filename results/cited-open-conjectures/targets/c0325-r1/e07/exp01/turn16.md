```python
from pathlib import Path
from collections import Counter
import tempfile, subprocess, base64, zlib, time

# Remaining (8,10) six-red p-line case: the two exterior reds A,B
# are collinear with p. Put AB at infinity. Then p=(1,1,0),
# A,B are the two coordinate directions and L is y=x. All ten
# blues are finite. The six red levels occur once on each axis;
# each list of four extra levels has a repetition by unsafety.
# Every blue owns a red secant, so its x or y is a red level.
# Consequently exactly two blues have two red coordinates.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using V=vector<int>;
using T=array<int,4>;
int K,M,X[12],Y[12],opt[144][144],can[144][144];
int order[8],sel[10],nsel;
long long layouts,reps,nodes,fulls,unions,locals,weighted;
int sg(int t){return (t>0)-(t<0);}
int df(int a,int b,int i){return (a>i)-(b>i);}
int x(int a){return a/K;}int y(int a){return a%K;}
int det(int a,int b,int cx,int cy){
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++)for(int j=i;j<K-1;j++){
  int z=df(x(a),cx,i)*df(y(b),cy,j)-df(y(a),cy,i)*df(x(b),cx,j);
  if(i!=j)z+=df(x(a),cx,j)*df(y(b),cy,i)-df(y(a),cy,j)*df(x(b),cx,i);
  pos|=z>0;neg|=z<0;if(pos&&neg)return 0;
 }
 return pos?1:neg?-1:0;
}
void init(){
 for(int a=0;a<K*K;a++)for(int b=0;b<K*K;b++){
  int m=0;
  if(x(a)!=y(a)&&x(b)!=y(b)&&x(a)!=x(b)&&y(a)!=y(b)){
   for(int d=0;d<K;d++)if(x(a)!=d&&y(a)!=d&&x(b)!=d&&y(b)!=d&&!det(a,b,d,d))m|=1<<d;
   bool pos=false,neg=false;
   for(int i=0;i<K-1;i++){int z=df(x(a),x(b),i)-df(y(a),y(b),i);pos|=z>0;neg|=z<0;}
   if(pos==neg)m|=1<<K;
  }
  opt[a][b]=m;
 }
}
bool pencil(int h){
 int P=sel[h],ds[10],who[10],n=0,ab[10][10][13]{};
 for(int j=0;j<10;j++){int b=sel[j];if(x(P)!=x(b)&&y(P)!=y(b)){
  ds[n]=can[P][b];who[n++]=b;}}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  int B=who[i],C=who[j],sig=det(B,C,x(P),y(P));
  for(int b=ds[i];b;b&=b-1)for(int c=ds[j];c;c&=c-1){
   int v=__builtin_ctz(b),w=__builtin_ctz(c);
   int t=sg(w-v)*sg(y(P)-x(P))*sg(x(B)-x(P))*(v==K?1:sg(v-x(P)))
                              *sg(x(C)-x(P))*(w==K?1:sg(w-x(P)));
   if(!sig||sig==t){ab[i][j][v]|=1<<w;ab[j][i][w]|=1<<v;}
  }
 }
 auto dfs=[&](auto&&self,int used)->bool{
  if(used==(1<<n)-1)return true;int i=-1;
  for(int j=0;j<n;j++)if(!(used>>j&1)&&(i<0||__builtin_popcount(ds[j])<__builtin_popcount(ds[i])))i=j;
  for(int b=ds[i];b;b&=b-1){int v=__builtin_ctz(b),save[10];copy(ds,ds+n,save);bool ok=true;
   for(int j=0;j<n;j++)if(i!=j&&!(used>>j&1)&&!(ds[j]&=ab[i][j][v]))ok=false;
   if(ok&&self(self,used|(1<<i)))return true;copy(save,save+n,ds);
  }
  return false;
 };return dfs(dfs,0);
}
bool mayadd(int a){
 if(x(a)==y(a))return false;
 for(int i=0;i<nsel;i++){int b=sel[i];if(x(a)!=x(b)&&y(a)!=y(b)&&!can[a][b])return false;}
 return true;
}
void finish(int weight){
 fulls++;int seen=0;
 for(int i=0;i<10;i++)for(int j=0;j<i;j++)seen|=can[sel[i]][sel[j]];
 // Each finite diagonal red must be on a non-axis secant of blues:
 // its own horizontal and vertical already each contain another red.
 if((seen&M)!=M)return;
 unions++;for(int i=0;i<10;i++)if(!pencil(i))return;
 locals++;weighted+=weight;
 printf("%d %d %d",K,M,weight);for(int a:sel)printf(" %d",a);puts("");
}
void dfs(int i,int ux,int uy,int last,int weight){
 nodes++;
 if(i==8){
  assert(__builtin_popcount(ux)==2&&__builtin_popcount(uy)==2);
  int a=__builtin_ctz(ux),b=__builtin_ctz(ux&(ux-1));
  for(int t=uy;t;t&=t-1){int v=__builtin_ctz(t),w=__builtin_ctz(uy^(1<<v));
   int P=a*K+v,Q=b*K+w;if(!mayadd(P))continue;
   sel[nsel++]=P;if(mayadd(Q)){sel[nsel++]=Q;finish(weight);nsel--;}nsel--;
  }
  return;
 }
 int g=order[i],isY=(g>=K),d=g%K,avail=isY?ux:uy;
 if(i&&order[i-1]==g)avail&=~((2<<last)-1);
 for(int t=avail;t;t&=t-1){int j=__builtin_ctz(t);int P=isY?j*K+d:d*K+j;
  if(!mayadd(P))continue;
  sel[nsel++]=P;dfs(i+1,isY?ux^(1<<j):ux,isY?uy:uy^(1<<j),j,weight);nsel--;
 }
}
using Key=array<int,36>;
Key key(int rev,int tr){Key a{};
 for(int i=0;i<K;i++){int j=rev?K-1-i:i;a[i]=M>>j&1;a[12+i]=tr?Y[j]:X[j];a[24+i]=tr?X[j]:Y[j];}
 return a;
}
int main(){
 for(K=7;K<=12;K++){init();int full=(1<<K)-1;
  for(M=0;M<=full;M++)if(__builtin_popcount(M)==6){
   for(int a=0;a<K*K;a++)for(int b=0;b<K*K;b++)can[a][b]=opt[a][b]&(M|1<<K);
   vector<T> ext;
   for(int a=0;a<K;a++)if(!(M>>a&1))for(int b=a;b<K;b++)if(!(M>>b&1))
    for(int c=b;c<K;c++)if(!(M>>c&1))for(int d=c;d<K;d++)if(!(M>>d&1)&&(a==b||b==c||c==d))
     ext.push_back({a,b,c,d});
   for(T a:ext)for(T b:ext){
    int used=M;for(int j:a)used|=1<<j;for(int j:b)used|=1<<j;if(used!=full)continue;
    fill(X,X+K,0);fill(Y,Y+K,0);for(int j:a)X[j]++;for(int j:b)Y[j]++;
    layouts++;auto k=key(0,0);array<Key,4> ks={k,key(0,1),key(1,0),key(1,1)};
    sort(ks.begin(),ks.end());if(ks[0]!=k)continue;reps++;
    vector<pair<int,int>> gr;
    for(int i=0;i<K;i++){if(X[i])gr.push_back({-X[i],i});if(Y[i])gr.push_back({-Y[i],K+i});}
    sort(gr.begin(),gr.end());int h=0;
    for(auto [m,d]:gr)for(int j=0;j<-m;j++)order[h++]=d;assert(h==8);
    dfs(0,M,M,-1,unique(ks.begin(),ks.end())-ks.begin());
   }
  }
  fprintf(stderr,"K<=%d: layouts %lld orbit reps %lld nodes %lld pair-compatible %lld unsafe-union %lld local-pencil %lld weighted %lld\n",
    K,layouts,reps,nodes,fulls,unions,locals,weighted);fflush(stderr);
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    s=Path(d)/'q.cpp';e=Path(d)/'q';s.write_text(src)
    subprocess.run(['g++','-std=c++17','-O3',str(s),'-o',str(e)],check=True)
    records=subprocess.check_output([str(e)],text=True).splitlines()
print("8,10 AB through p, surviving layouts",len(records),
      "by #levels",dict(Counter(int(r.split()[0]) for r in records)),flush=True)
blob=base64.b85encode(zlib.compress('\n'.join(records).encode(),9)).decode()
if len(blob)<20000:print("portable records (K,M,layout orbit size,10 cells encoded K*x+y)",blob)
else:print("first records",records[:6],"compressed length",len(blob))
```
