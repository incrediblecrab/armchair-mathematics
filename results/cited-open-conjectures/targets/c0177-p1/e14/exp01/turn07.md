```python
from pathlib import Path
from collections import Counter
import networkx as nx, base64, zlib, tempfile, subprocess
blob=r"""c-mEz+iu%142JLhQk14Dl;gBYkb3G?WK3aW@s<D%3bb}x?A=GoC*{WAXCC!a_FYqDtH-OxY;~ZVpU)-R?%W=cwwbH1;7psjui()ze|Z<*|3egB|9x@f6(CZ!ZmKt!>=TuWDhmPR{TCPoIq>_>iu1;p&k6!gHeoy2AC;rYey!Fp**%YBltHQ4*WOQcx_Ud$(A7`U3rXzihlA0+G;{o>u?|;YL9=r!xW(@bKm*?UumbQSep<i+0pX~i%{KiCf(f(tVlmv&f(Jlj6EEdv$!+f8^po4njes6Nd*m^WgZCjF15O9vTvA?T8^`#IQ%7uA**9QGD^L+ha1LgCUxHoq`T}6gb@-Z$!T3Ars}bHsGo{q1)lFsbl7`9;UQjDA6ci4KO}PY%8ikHHD2YK<kRW_ZbVi>@$Fc`gET}P+{X<H%Grrz#p)Y;fNHA%{m^SK5ZnU4Vlia0pZ+*DK8L#Y38a<UaSEaWa&Zu!*C?lSdn-jeeMJw?}B&F4W#WrpsqGoSckT2my-y-X5jv#m`DLt=Xa$d&tyq6uNN}eURy^%enD}%5%DSC8@42(;G@a&f(lyFLN1(RIC0vFtIFz0&m6DFm)63DlT5S&QYNp3q|(T;-)GT15@R>q}>b6=v)9gncV0$T00=gOYHBV%Ui{PbBJEimrquS`W@@sD4Q&@t{QqG9iq@o@-7k=^Dl2|nwb`&-ySD`Q-&%M&l7p48yGQCpQiQaq9Lt@&rPCFH%e<4@*f_#(w0)PH@0n?V"""
caps=[nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(blob)).splitlines()]
data="".join(f"{len(g)} {g.number_of_edges()} "+" ".join(f"{a} {b}" for a,b in g.edges())+"\n" for g in caps)
lib=r'''
#include <bits/stdc++.h>
using namespace std;
using V=vector<int>;using U=uint32_t;
const int P=18,K=1889568,pw[]={1,18,324,5832,104976,1889568},rad[]={1,1,2,3};
int A[P],B[P],D[P],id[4][4][2],sw[P],mate[P][2],nm[P],ord[P];
int lu[120][5832],lv[120][324];
int perm(int s,int p){return lu[p][s%5832]+lv[p][s/5832];}
vector<pair<int,int>> letters,go[P][P];
V up[K];int wt[K],seen[K],ep;
void init(){
 int z=0;
 for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)
  for(int d=(a==3||b==3);d<=1;d++){A[z]=a;B[z]=b;D[z]=d;id[a][b][d]=z++;}
 assert(z==P);
 for(int t=0;t<P;t++){
  sw[t]=id[B[t]][A[t]][D[t]];
  for(int u=0;u<P;u++)if(A[t]==B[u]&&B[t]==A[u]&&D[t]+D[u]-(A[t]==3)-(B[t]==3)<=1)mate[t][nm[t]++]=u;
  for(int u=0;u<P;u++){
   int a=A[t],x=B[t],c=A[u],y=B[u];if(x==y)continue;
   for(int h=0;h<4;h++)for(int k=0;k<4;k++){
    if(h==x||k==y)continue;
    int dx=(a==3)+(x==3)+(y==3)+(h==3),dy=(c==3)+(y==3)+(x==3)+(k==3);
    if(dx+dy-(x==3)-(y==3)>1)continue;
    if((a==2)+(x==2)+(y==2)+(h==2)>1||(c==2)+(x==2)+(y==2)+(k==2)>1)continue;
    if(D[t]+dx-(a==3)-(x==3)>1||D[u]+dy-(c==3)-(y==3)>1)continue;
    go[t][u].emplace_back(id[x][h][dx],id[y][k][dy]);
   }
  }
 }
 for(int j=1;j<5;j++)for(int i=0;i<j;i++)letters.emplace_back(i,j);
 array<int,5> p={0,1,2,3,4};int l=0;
 do{
  for(int j=0;j<5832;j++)lu[l][j]=(j%18)*pw[p[0]]+(j/18%18)*pw[p[1]]+(j/324)*pw[p[2]];
  for(int j=0;j<324;j++)lv[l][j]=(j%18)*pw[p[3]]+(j/18)*pw[p[4]];
  ++l;
 }while(next_permutation(p.begin(),p.end()));
 for(int s=0;s<K;s++){
  up[s].push_back(s);
  for(int j=0;j<5;j++){
   int t=s/pw[j]%P;
   if(!D[t]){int k=up[s].size();for(int i=0;i<k;i++)up[s].push_back(up[s][i]+pw[j]);}
   else if(A[t]!=3&&B[t]!=3)wt[s]++;
  }
 }
}
struct Profile{V v;int mass=0;};
Profile compress(V v){
 sort(v.begin(),v.end(),[](int a,int b){return wt[a]<wt[b];});
 ++ep;Profile S;
 for(int s:v)if(seen[s]!=ep){
  S.v.push_back(s);
  for(int u:up[s])if(seen[u]!=ep){seen[u]=ep;S.mass++;}
 }
 mt19937 rng(17011);shuffle(S.v.begin(),S.v.end(),rng);return S;
}
struct Gen{
 int n,nb[24]{},p[5],ds[24][24]{},order[24]{},near[24][4]{},used[4]{},col[24]{};
 V v;
 void dfs(int i){
  if(i==n+5){
   int s=0;
   for(int j=0;j<5;j++){
    int a=col[p[j]],b=col[n+j],d=!!(used[3]&(nb[p[j]]|1<<p[j]));
    s+=pw[j]*id[a][b][d];
   }
   if(seen[s]!=ep){seen[s]=ep;v.push_back(s);}return;
  }
  int x=order[i];
  for(int c=0;c<4;c++)if(!(used[c]&near[x][c])){
   col[x]=c;used[c]^=1<<x;dfs(i+1);used[c]^=1<<x;
  }
 }
 Profile read(){
  int m;cin>>n>>m;while(m--){int a,b;cin>>a>>b;nb[a]|=1<<b;nb[b]|=1<<a;}
  int k=0,N=n+5;
  for(int x=0;x<n;x++)if(__builtin_popcount(nb[x])==2){p[k]=x;nb[x]|=1<<(n+k);nb[n+k++]=1<<x;}assert(k==5);
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)ds[i][j]=(i==j?0:(nb[i]>>j&1)?1:99);
  for(int k=0;k<N;k++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
  int vis=0;
  for(int i=0;i<N;i++){
   int best=-1,score=-1;
   for(int j=0;j<N;j++)if(!(vis>>j&1)){
    int s=0;for(int k=0;k<N;k++)if(vis>>k&1)s+=ds[j][k]==1?100:ds[j][k]==2?30:ds[j][k]==3?7:0;
    s=4*s+__builtin_popcount(nb[j]);if(s>score){best=j;score=s;}
   }
   order[i]=best;vis|=1<<best;
   for(int c=0;c<4;c++)for(int j=0;j<N;j++)if(ds[best][j]<=rad[c])near[best][c]|=1<<j;
  }
  ++ep;dfs(0);return compress(std::move(v));
 }
};
Profile step(const Profile& S,int l){
 auto [i,j]=letters[l];++ep;V out;
 for(int s:S.v){
  int t=s/pw[i]%P,u=s/pw[j]%P,base=s-t*pw[i]-u*pw[j];
  for(auto [v,w]:go[t][u]){
   int h=base+v*pw[i]+w*pw[j];if(seen[h]!=ep){seen[h]=ep;out.push_back(h);}
  }
 }
 return compress(std::move(out));
}
static uint8_t in[K];
void load(const Profile& s){for(int x:s.v)for(int y:up[x])in[y]=1;}
void clear(const Profile& s){for(int x:s.v)for(int y:up[x])in[y]=0;}
bool sub(const Profile& a,const Profile& b){
 if(a.mass>b.mass)return false;
 for(int j=0;j<120;j++){
  bool ok=true;for(int x:a.v)if(!in[perm(x,j)]){ok=false;break;}if(ok)return true;
 }
 return false;
}
'''
main=r'''
int main(){
 init();vector<Profile> caps;for(int i=0;i<104;i++)caps.push_back(Gen().read());
 auto stats=[](const vector<Profile>& S){V v,m;for(auto &s:S){v.push_back(s.v.size());m.push_back(s.mass);}
 sort(v.begin(),v.end());sort(m.begin(),m.end());
 cerr<<"count "<<v.size()<<" minimal signatures(min/median/max) "<<v.front()<<"/"<<v[v.size()/2]<<"/"<<v.back()
     <<" up-masses "<<m.front()<<"/"<<m[m.size()/2]<<"/"<<m.back()<<"\n";};
 stats(caps);
 vector<Profile> kids;
 for(auto &c:caps)for(int l=0;l<10;l++)kids.push_back(step(c,l));
 stats(kids);
 vector<int> I(kids.size());iota(I.begin(),I.end(),0);
 sort(I.begin(),I.end(),[&](int a,int b){return make_pair(kids[a].mass,a)<make_pair(kids[b].mass,b);});
 vector<int> basis;
 for(int k:I){
  auto& s=kids[k];load(s);bool found=false;
  for(int b:basis)if(sub(kids[b],s)){found=true;break;}
  if(!found)basis.push_back(k);
  clear(s);
 }
 cerr<<"one-letter minimal under symmetry and flag dominance: "<<basis.size()<<"\n";
 for(int i:basis)cout<<i<<" ";cout<<endl;
 int n=0,rc=0;for(int b:basis)for(int l=0;l<10;l++){
  auto s=step(kids[b],l);load(s);bool found=false;
  for(int h:basis)if(sub(kids[h],s)){found=true;break;}
  if(found)++n;else{
   for(int h=1;h<104;h++)if(sub(caps[h],s)){rc++;break;}
  }
  clear(s);
 }
 cerr<<"second-letter basis transitions "<<10*basis.size()<<" covered by first basis "<<n
     <<"; additional by a nonpentagonal initial cap "<<rc<<"\n";
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"c.cpp";s.write_text(lib+main);exe=Path(t)/"c"
    subprocess.run(["g++","-O3","-std=c++17",str(s),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=data,text=True,check=True)
print("Reusable header, zlib/base85:",base64.b85encode(zlib.compress(lib.encode(),9)).decode())
```
