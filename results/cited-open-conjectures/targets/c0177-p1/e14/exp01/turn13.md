```python
from pathlib import Path
import base64, zlib, tempfile, subprocess
import networkx as nx

blob=r"""c-mEz+iu%142JLhQk14Dl;gBYkb3G?WK3aW@s<D%3bb}x?A=GoC*{WAXCC!a_FYqDtH-OxY;~ZVpU)-R?%W=cwwbH1;7psjui()ze|Z<*|3egB|9x@f6(CZ!ZmKt!>=TuWDhmPR{TCPoIq>_>iu1;p&k6!gHeoy2AC;rYey!Fp**%YBltHQ4*WOQcx_Ud$(A7`U3rXzihlA0+G;{o>u?|;YL9=r!xW(@bKm*?UumbQSep<i+0pX~i%{KiCf(f(tVlmv&f(Jlj6EEdv$!+f8^po4njes6Nd*m^WgZCjF15O9vTvA?T8^`#IQ%7uA**9QGD^L+ha1LgCUxHoq`T}6gb@-Z$!T3Ars}bHsGo{q1)lFsbl7`9;UQjDA6ci4KO}PY%8ikHHD2YK<kRW_ZbVi>@$Fc`gET}P+{X<H%Grrz#p)Y;fNHA%{m^SK5ZnU4Vlia0pZ+*DK8L#Y38a<UaSEaWa&Zu!*C?lSdn-jeeMJw?}B&F4W#WrpsqGoSckT2my-y-X5jv#m`DLt=Xa$d&tyq6uNN}eURy^%enD}%5%DSC8@42(;G@a&f(lyFLN1(RIC0vFtIFz0&m6DFm)63DlT5S&QYNp3q|(T;-)GT15@R>q}>b6=v)9gncV0$T00=gOYHBV%Ui{PbBJEimrquS`W@@sD4Q&@t{QqG9iq@o@-7k=^Dl2|nwb`&-ySD`Q-&%M&l7p48yGQCpQiQaq9Lt@&rPCFH%e<4@*f_#(w0)PH@0n?V"""
caps=[nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(blob)).splitlines()]
data="".join(f"{len(g)} {g.number_of_edges()} "+" ".join(f"{a} {b}" for a,b in g.edges())+"\n" for g in caps)

# Test the saturated three-rail basis against actual closures. Allow zero,
# one or two arbitrary fringe letters next to EACH cap before imposing low
# cuts. Idle edges join the caps directly, with completely unrestricted colours.
cpp=r'''
#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
const int P=18,N=5832,I=324,rad[]={1,1,2,3},pw[]={1,18,324};
int A[P],B[P],D[P],id[4][4][2],pm[6][8],stamp[1889568],epoch;
vector<int> mate[I],dest[3][N];
const pair<int,int> letters[]={{0,1},{0,2},{1,2}};
using Row=array<W,N>;
using Table=array<W,I>;
using Mask=array<W,12>;
W obligation[][2]={
 {0,0xff00ull},{0xcc00ull,0xcc00000000ull},
 {0x8800ull,0xff000000ull},{0,0xff00ff000000ull},
 {0xff000000ull,0xff000000ull},{0xff000000ull,0xff0000000000ull}
};
void init(){
 int z=0;
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)
 for(int d=(a==3||b==3);d<=1;d++){A[z]=a;B[z]=b;D[z]=d;id[a][b][d]=z++;}
 auto ok=[](int t,int u){return A[t]==B[u]&&B[t]==A[u]&&D[t]+D[u]-(A[t]==3)-(B[t]==3)<=1;};
 for(int s=0;s<I;s++)for(int t=0;t<I;t++)if(ok(s%P,t%P)&&ok(s/P,t/P))mate[s].push_back(t);
 array<int,3> p={0,1,2};int n=0;
 do{for(int m=0;m<8;m++)for(int i=0;i<3;i++)pm[n][m]|=((m>>i)&1)<<p[i];++n;}while(next_permutation(p.begin(),p.end()));
 for(int l=0;l<3;l++){auto [i,j]=letters[l];
  for(int s=0;s<N;s++){
   int u=s/pw[i]%P,v=s/pw[j]%P,a=A[u],b=A[v],x=B[u],y=B[v];
   if(x==y)continue;
   for(int h=0;h<4;h++)for(int k=0;k<4;k++){
    if(h==x||k==y)continue;
    int e=(a==3)+(x==3)+(y==3)+(h==3),f=(b==3)+(x==3)+(y==3)+(k==3);
    if(e+f-(x==3)-(y==3)>1||D[u]+e-(a==3)-(x==3)>1||D[v]+f-(b==3)-(y==3)>1)continue;
    if((a==2)+(x==2)+(y==2)+(h==2)>1||(b==2)+(x==2)+(y==2)+(k==2)>1)continue;
    dest[l][s].push_back(s+(id[x][h][e]-u)*pw[i]+(id[y][k][f]-v)*pw[j]);
   }
  }
 }
}
struct Gen{
 int n,nb[24]{},p[5],ds[24][24]{},ord[24]{},near[24][4]{},used[4]{},col[24]{};
 vector<array<uint8_t,5>> out;
 void dfs(int t){
  if(t==n+5){
   int s=0;array<uint8_t,5> g;
   for(int j=0;j<5;j++){
    g[j]=id[col[p[j]]][col[n+j]][!!(used[3]&(nb[p[j]]|(1<<p[j])))];s=s*P+g[j];
   }
   if(stamp[s]!=epoch){stamp[s]=epoch;out.push_back(g);}return;
  }
  int x=ord[t];for(int c=0;c<4;c++)if(!(used[c]&near[x][c])){
   col[x]=c;used[c]^=1<<x;dfs(t+1);used[c]^=1<<x;
  }
 }
 void read(){
  int m;cin>>n>>m;while(m--){int a,b;cin>>a>>b;nb[a]|=1<<b;nb[b]|=1<<a;}
  int k=0,V=n+5;
  for(int x=0;x<n;x++)if(__builtin_popcount((unsigned)nb[x])==2){
   p[k]=x;nb[x]|=1<<(n+k);nb[n+k]=1<<x;++k;
  }assert(k==5);
  for(int i=0;i<V;i++)for(int j=0;j<V;j++)ds[i][j]=(i==j?0:(nb[i]>>j&1)?1:99);
  for(int k=0;k<V;k++)for(int i=0;i<V;i++)for(int j=0;j<V;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
  int vis=0;for(int t=0;t<V;t++){
   int best=-1,score=-1;
   for(int j=0;j<V;j++)if(!(vis>>j&1)){
    int s=0;for(int k=0;k<V;k++)if(vis>>k&1)s+=ds[j][k]==1?100:ds[j][k]==2?30:ds[j][k]==3?7:0;
    s=4*s+__builtin_popcount((unsigned)nb[j]);if(s>score){best=j;score=s;}
   }
   ord[t]=best;vis|=1<<best;
   for(int c=0;c<4;c++)for(int j=0;j<V;j++)if(ds[best][j]<=rad[c])near[best][c]|=1<<j;
  }
  ++epoch;dfs(0);
 }
};
struct H{
 size_t operator()(const Mask& m) const{
  W h=0x9e3779b97f4a7c15ull;for(W v:m)h=(h^v)*1099511628211ull;return h^(h>>32);
 }
};
using Dict=unordered_map<Mask,int,H>;
bool intersects(const Mask &a,const Mask &b){
 for(int i=0;i<12;i++)if(a[i]&b[i])return true;
 return false;
}
int main(){
 init();vector<vector<pair<uint16_t,uint16_t>>> pieces;
 for(int c=0;c<104;c++){
  Gen g;g.read();if(!c)assert(g.out.size()==1840);
  for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int j=b+1;j<5;j++){
   int idle[2],n=0;for(int i=0;i<5;i++)if(i!=a&&i!=b&&i!=j)idle[n++]=i;
   pieces.emplace_back();auto &v=pieces.back();v.reserve(g.out.size());
   for(auto s:g.out)v.emplace_back(s[a]+P*s[b]+324*s[j],s[idle[0]]+P*s[idle[1]]);
  }
 }
 vector<Row> rel(1);
 for(int m=0;m<8;m++)for(int f=0;f<8;f++){
  int s=0;for(int i=0;i<3;i++){int x=m>>i&1;s+=pw[i]*id[x][1^x][f>>i&1];}
  rel[0][s]=W(1)<<(8*m+(7^f));
 }
 for(int depth=0;depth<=2;depth++){
  Dict left;array<Dict,6> right;
  // Convert the six globally oriented obligations to local cap coordinates.
  W want[6][6][2]{},begin[6][2]{};
  for(int p=0;p<6;p++)for(int m=0;m<8;m++)for(int f=0;f<8;f++){
   int t=8*m+f;
   for(int k=0;k<2;k++){
    if(pm[p][m]==k+1)begin[p][k]|=W(1)<<t;
    for(int h=0;h<6;h++)if(obligation[h][k]>>(8*(7^pm[p][m])+pm[p][f])&1)
     want[h][p][k]|=W(1)<<t;
   }
  }
  for(const auto &v:pieces)for(const auto &r:rel){
   Table tab{},rev{};
   for(auto [s,i]:v)tab[i]|=r[s];
   for(int i=0;i<I;i++)for(int j:mate[i])rev[j]|=tab[i];
   for(int p=0;p<6;p++)for(int flip=0;flip<2;flip++){
    Mask L{};array<Mask,6> R{};
    for(int i=0;i<I;i++){
     int j=flip?i/P+P*(i%P):i;W bit=W(1)<<(j&63);
     for(int k=0;k<2;k++){
      int off=6*k+j/64;
      if(tab[i]&begin[p][k])L[off]|=bit;
      for(int h=0;h<6;h++)if(rev[i]&want[h][p][k])R[h][off]|=bit;
     }
    }
    ++left[L];for(int h=0;h<6;h++)++right[h][R[h]];
   }
  }
  long long total=pieces.size()*rel.size()*12;
  cout<<"Fringe length at each end "<<depth<<", oriented ends "<<total
      <<", distinct left tables "<<left.size()<<", end pairs per obligation "<<total*total<<"\n";
  for(int h=0;h<6;h++){
   long long misses=0,types=0;
   for(auto &[a,c]:left)for(auto &[b,k]:right[h])if(!intersects(a,b)){misses+=(long long)c*k;types++;}
   cout<<"  basis "<<h<<": distinct right tables "<<right[h].size()
       <<"; pairs not certified by restricted relation "<<misses<<" ("<<types<<" distinct table pairs)\n";
  }
  cout<<flush;
  if(depth<2){
   vector<Row> ext(3*rel.size());
   for(size_t w=0;w<rel.size();w++)for(int l=0;l<3;l++)for(int s=0;s<N;s++)
    for(int t:dest[l][s])ext[3*w+l][s]|=rel[w][t];
   rel.swap(ext);
  }
 }
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"c.cpp";e=Path(t)/"c";s.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=data,text=True,check=True)
```
