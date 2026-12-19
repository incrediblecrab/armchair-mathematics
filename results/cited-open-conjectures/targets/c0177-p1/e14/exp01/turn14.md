```python
from pathlib import Path
import base64, zlib, tempfile, subprocess
import networkx as nx

blob = r"""c-mEz+iu%142JLhQk14Dl;gBYkb3G?WK3aW@s<D%3bb}x?A=GoC*{WAXCC!a_FYqDtH-OxY;~ZVpU)-R?%W=cwwbH1;7psjui()ze|Z<*|3egB|9x@f6(CZ!ZmKt!>=TuWDhmPR{TCPoIq>_>iu1;p&k6!gHeoy2AC;rYey!Fp**%YBltHQ4*WOQcx_Ud$(A7`U3rXzihlA0+G;{o>u?|;YL9=r!xW(@bKm*?UumbQSep<i+0pX~i%{KiCf(f(tVlmv&f(Jlj6EEdv$!+f8^po4njes6Nd*m^WgZCjF15O9vTvA?T8^`#IQ%7uA**9QGD^L+ha1LgCUxHoq`T}6gb@-Z$!T3Ars}bHsGo{q1)lFsbl7`9;UQjDA6ci4KO}PY%8ikHHD2YK<kRW_ZbVi>@$Fc`gET}P+{X<H%Grrz#p)Y;fNHA%{m^SK5ZnU4Vlia0pZ+*DK8L#Y38a<UaSEaWa&Zu!*C?lSdn-jeeMJw?}B&F4W#WrpsqGoSckT2my-y-X5jv#m`DLt=Xa$d&tyq6uNN}eURy^%enD}%5%DSC8@42(;G@a&f(lyFLN1(RIC0vFtIFz0&m6DFm)63DlT5S&QYNp3q|(T;-)GT15@R>q}>b6=v)9gncV0$T00=gOYHBV%Ui{PbBJEimrquS`W@@sD4Q&@t{QqG9iq@o@-7k=^Dl2|nwb`&-ySD`Q-&%M&l7p48yGQCpQiQaq9Lt@&rPCFH%e<4@*f_#(w0)PH@0n?V"""
caps = [nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(blob)).splitlines()]
assert len(caps) == 104
data = "".join(f"{len(g)} {g.number_of_edges()} "+
               " ".join(f"{a} {b}" for a,b in g.edges())+"\n" for g in caps)

# Compute a SEPARATE inductive subset for each actual one-letter prefix.
# Unlike intersecting all 1,040 roots, this retains cap-specific witnesses.
# Normalise after every letter: move its two rails to the front, otherwise
# preserve order. Every physical next letter is still tested. A nonempty
# kernel accepting every closing bijection proves arbitrary suffix length.
cpp = r'''
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using W=uint64_t;
const int P=18,K=1889568,pw[]={1,18,324,5832,104976},rad[]={1,1,2,3};
int A[P],B[P],D[P],id[4][4][2],base_[10][5832],permlo[120][5832],permhi[120][324];
V pred[10][324],mate[P];
array<int,5> norm_[10];
vector<pair<int,int>> letters;
static W accept_[104][(K+63)/64];
static unsigned char in_[K];
int perm(int s,int p){return permlo[p][s%5832]+permhi[p][s/5832];}
void init(){
 int z=0;
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)
  for(int d=(a==3||b==3);d<=1;d++){A[z]=a;B[z]=b;D[z]=d;id[a][b][d]=z++;}
 assert(z==P);
 for(int u=0;u<P;u++)for(int v=0;v<P;v++)
  if(A[u]==B[v]&&B[u]==A[v]&&D[u]+D[v]-(A[u]==3)-(B[u]==3)<=1)mate[u].push_back(v);
 for(int j=1;j<5;j++)for(int i=0;i<j;i++){
  int l=letters.size();letters.emplace_back(i,j);auto &p=norm_[l];p[0]=i;p[1]=j;
  int k=2;for(int a=0;a<5;a++)if(a!=i&&a!=j)p[k++]=a;
  for(int r=0;r<5832;r++)base_[l][r]=(r%18)*pw[p[2]]+(r/18%18)*pw[p[3]]+(r/324)*pw[p[4]];
  for(int u=0;u<P;u++)for(int v=0;v<P;v++){
   int a=A[u],b=A[v],x=B[u],y=B[v];if(x==y)continue;
   for(int h=0;h<4;h++)for(int k=0;k<4;k++){
    if(h==x||k==y)continue;
    int e=(a==3)+(x==3)+(y==3)+(h==3),f=(b==3)+(x==3)+(y==3)+(k==3);
    if(e+f-(x==3)-(y==3)>1||D[u]+e-(a==3)-(x==3)>1||D[v]+f-(b==3)-(y==3)>1)continue;
    if((a==2)+(x==2)+(y==2)+(h==2)>1||(b==2)+(x==2)+(y==2)+(k==2)>1)continue;
    // Raising a flag weakens a feasible guarantee, never strengthens it.
    for(int ee=e;ee<=1;ee++)for(int ff=f;ff<=1;ff++)
     pred[l][id[x][h][ee]+18*id[y][k][ff]].push_back(u*pw[i]+v*pw[j]);
   }
  }
  for(auto &v:pred[l]){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
 }
 array<int,5> p={0,1,2,3,4};int k=0;
 do{
  for(int s=0;s<5832;s++)permlo[k][s]=s%18*pw[p[0]]+(s/18%18)*pw[p[1]]+s/324*pw[p[2]];
  for(int s=0;s<324;s++)permhi[k][s]=s%18*pw[p[3]]+s/18*pw[p[4]];
  ++k;
 }while(next_permutation(p.begin(),p.end()));
}
struct Gen{
 int n,nb[24]{},p[5],ds[24][24]{},ord[24]{},near[24][4]{},used[4]{},col[24]{};
 V v;
 void dfs(int i){
  if(i==n+5){
   int s=0;for(int j=0;j<5;j++)
    s+=pw[j]*id[col[p[j]]][col[n+j]][!!(used[3]&(nb[p[j]]|1<<p[j]))];
   if(!in_[s]){v.push_back(s);in_[s]=1;}return;
  }
  int x=ord[i];for(int c=0;c<4;c++)if(!(used[c]&near[x][c])){
   col[x]=c;used[c]^=1<<x;dfs(i+1);used[c]^=1<<x;
  }
 }
 V read(){
  int m;cin>>n>>m;while(m--){int a,b;cin>>a>>b;nb[a]|=1<<b;nb[b]|=1<<a;}
  int k=0,N=n+5;for(int x=0;x<n;x++)if(__builtin_popcount((unsigned)nb[x])==2){
   p[k]=x;nb[x]|=1<<(n+k);nb[n+k]=1<<x;++k;
  }assert(k==5);
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)ds[i][j]=(i==j?0:(nb[i]>>j&1)?1:99);
  for(int k=0;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
  int vis=0;for(int i=0;i<N;i++){
   int best=-1,score=-1;
   for(int j=0;j<N;j++)if(!(vis>>j&1)){
    int s=0;for(int h=0;h<N;h++)if(vis>>h&1)s+=ds[j][h]==1?100:ds[j][h]==2?30:ds[j][h]==3?7:0;
    s=4*s+__builtin_popcount((unsigned)nb[j]);if(s>score){best=j;score=s;}
   }
   ord[i]=best;vis|=1<<best;
   for(int c=0;c<4;c++)for(int j=0;j<N;j++)if(ds[best][j]<=rad[c])near[best][c]|=1<<j;
  }
  dfs(0);for(int x:v)in_[x]=0;return move(v);
 }
};
void matches(int c,int s,int i,int h){
 if(i==5){accept_[c][h/64]|=W(1)<<(h%64);return;}
 for(int t:mate[s%18])matches(c,s/18,i+1,h+pw[i]*t);
}
V upward(const V &v){
 V out;for(int s:v){
  int coords[32]={s},n=1;
  for(int j=0;j<5;j++)if(!D[s/pw[j]%P]){
   for(int i=0;i<n;i++)coords[n+i]=coords[i]+pw[j];n*=2;
  }
  for(int i=0;i<n;i++)if(!in_[coords[i]]){in_[coords[i]]=1;out.push_back(coords[i]);}
 }
 for(int s:out)in_[s]=0;return out;
}
inline bool reachable(int s,int l){
 auto b=in_+base_[l][s/324];for(int x:pred[l][s%324])if(b[x])return true;
 return false;
}
V firststep(const V &cap,int l){
 for(int s:cap)in_[s]=1;
 V out;for(int q=0;q<324;q++)if(pred[l][q].size())
  for(int s=q;s<K;s+=324)if(reachable(s,l))out.push_back(s);
 for(int s:cap)in_[s]=0;return out;
}
pair<V,int> kernel(V v,int nletter){
 for(int x:v)in_[x]=1;
 int rounds=0;V keep,del;
 do{
  keep.clear();del.clear();rounds++;
  for(int s:v){
   bool ok=true;for(int l=0;l<nletter;l++)if(!reachable(s,l)){ok=false;break;}
   (ok?keep:del).push_back(s);
  }
  for(int x:del)in_[x]=0;v.swap(keep);
 }while(!del.empty()&&!v.empty());
 for(int x:v)in_[x]=0;
 return {move(v),rounds};
}
int accepting(V v){
 if(v.empty())return 0;
 mt19937 rng(914);shuffle(v.begin(),v.end(),rng);
 int n=0;
 for(int c=0;c<104;c++){
  bool every=true;
  for(int p=0;p<120;p++){
   bool hit=false;for(int x:v){int h=perm(x,p);
    if(accept_[c][h/64]>>(h%64)&1){hit=true;break;}
   }
   if(!hit){every=false;break;}
  }
  n+=every;
 }
 return n;
}
int main(){
 init();vector<V> caps;
 for(int c=0;c<104;c++){
  V v=Gen().read();if(!c)assert(v.size()==1840);
  for(int s:v)matches(c,s,0,0);caps.push_back(upward(v));
 }
 auto start=chrono::steady_clock::now();
 vector<int> seeds={0,1,2,3,4,5,6,7,8,9};
 V rest(1030);iota(rest.begin(),rest.end(),10);mt19937 rng(20261203);shuffle(rest.begin(),rest.end(),rng);
 seeds.insert(seeds.end(),rest.begin(),rest.end());
 int checked=0;array<int,3> live{},full{},num{},big{},depth{};
 for(int seed:seeds){
  V root=firststep(caps[seed/10],seed%10);
  // 3, 6, 10 letters correspond to all choices on the first 3, 4, 5
  // rails in normalised coordinates; the other rails are never moved.
  int m=0;for(int L:{3,6,10}){
   auto [v,d]=kernel(root,L);int good=accepting(v);
   live[m]+=!v.empty();full[m]+=(good==104);num[m]+=good;big[m]=max(big[m],int(v.size()));depth[m]=max(depth[m],d);
   if(checked<2)cout<<"seed "<<seed<<" letters "<<L<<" fixed mass "<<v.size()<<" rounds "<<d<<" every-bijection accepting caps "<<good<<"\n";
   ++m;
  }
  ++checked;
  if(checked==10||checked==100||checked==500)cout<<"roots "<<checked<<" five-rail kernels accepting some cap (root/cap count) "<<num[2]<<endl;
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>195)break;
 }
 cout<<"Processed "<<checked<<" actual one-letter roots. Root id = 10*cap + first letter; letters ordered by larger then smaller port.\n";
 for(int i=0;i<3;i++)cout<<i+3<<" active rails: nonempty kernels "<<live[i]<<", all-104 roots "<<full[i]
   <<", certified root/closing-cap pairs (all bijections, arbitrary suffix) "<<num[i]<<"/"<<104*checked
   <<", largest kernel "<<big[i]<<", max rounds "<<depth[i]<<endl;
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"k.cpp"; e=Path(t)/"k"; s.write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=data,text=True,check=True)
```
