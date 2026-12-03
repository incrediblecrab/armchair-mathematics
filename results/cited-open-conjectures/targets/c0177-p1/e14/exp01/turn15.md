```python
from pathlib import Path
import base64, zlib, tempfile, subprocess
import networkx as nx

blob=r"""c-mEz+iu%142JLhQk14Dl;gBYkb3G?WK3aW@s<D%3bb}x?A=GoC*{WAXCC!a_FYqDtH-OxY;~ZVpU)-R?%W=cwwbH1;7psjui()ze|Z<*|3egB|9x@f6(CZ!ZmKt!>=TuWDhmPR{TCPoIq>_>iu1;p&k6!gHeoy2AC;rYey!Fp**%YBltHQ4*WOQcx_Ud$(A7`U3rXzihlA0+G;{o>u?|;YL9=r!xW(@bKm*?UumbQSep<i+0pX~i%{KiCf(f(tVlmv&f(Jlj6EEdv$!+f8^po4njes6Nd*m^WgZCjF15O9vTvA?T8^`#IQ%7uA**9QGD^L+ha1LgCUxHoq`T}6gb@-Z$!T3Ars}bHsGo{q1)lFsbl7`9;UQjDA6ci4KO}PY%8ikHHD2YK<kRW_ZbVi>@$Fc`gET}P+{X<H%Grrz#p)Y;fNHA%{m^SK5ZnU4Vlia0pZ+*DK8L#Y38a<UaSEaWa&Zu!*C?lSdn-jeeMJw?}B&F4W#WrpsqGoSckT2my-y-X5jv#m`DLt=Xa$d&tyq6uNN}eURy^%enD}%5%DSC8@42(;G@a&f(lyFLN1(RIC0vFtIFz0&m6DFm)63DlT5S&QYNp3q|(T;-)GT15@R>q}>b6=v)9gncV0$T00=gOYHBV%Ui{PbBJEimrquS`W@@sD4Q&@t{QqG9iq@o@-7k=^Dl2|nwb`&-ySD`Q-&%M&l7p48yGQCpQiQaq9Lt@&rPCFH%e<4@*f_#(w0)PH@0n?V"""
caps=[nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b85decode(blob)).splitlines()]
data="".join(f"{len(g)} {g.number_of_edges()} "+" ".join(f"{a} {b}" for a,b in g.edges())+"\n" for g in caps)

# Fix the two inactive edge signatures at the left end, not the colours
# on the three active edges. Saturate actual reachable 3-rail profiles.
cpp=r'''
#include <bits/stdc++.h>
using namespace std;
using W=uint64_t;
const int P=18,N=5832,L=92,pw[]={1,18,324},rad[]={1,1,2,3};
using R=array<W,L>;using Port=array<unsigned char,5>;
int A[P],B[P],D[P],id[4][4][2],pe[6][N],st[1889568],epoch;
bool ok[P][P];vector<int> mate3[N],up[N],mv[3][N];array<pair<int,int>,3> ls={{{0,1},{0,2},{1,2}}};
void put(R &r,int s){r[s/64]|=W(1)<<(s%64);}
int size_(const R&r){int n=0;for(W x:r)n+=__builtin_popcountll(x);return n;}
template<class F> void each(const R&r,F f){for(int j=0;j<L;j++)for(W x=r[j];x;x&=x-1)f(j*64+__builtin_ctzll(x));}
bool sub(const R&a,const R&b){for(int j=0;j<L;j++)if(a[j]&~b[j])return false;return true;}
bool hit(const R&a,const R&b){for(int j=0;j<L;j++)if(a[j]&b[j])return true;return false;}
void init(){
 int z=0;for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)for(int d=(a==3||b==3);d<=1;d++)
 {A[z]=a;B[z]=b;D[z]=d;id[a][b][d]=z++;}
 for(int u=0;u<P;u++)for(int v=0;v<P;v++)ok[u][v]=(A[u]==B[v]&&B[u]==A[v]&&D[u]+D[v]-(A[u]==3)-(B[u]==3)<=1);
 array<int,3> p={0,1,2};int j=0;
 do{for(int s=0;s<N;s++)for(int i=0;i<3;i++)pe[j][s]+=s/pw[i]%P*pw[p[i]];j++;}while(next_permutation(p.begin(),p.end()));
 for(int s=0;s<N;s++){
  up[s]={s};for(int i=0;i<3;i++)if(!D[s/pw[i]%P]){int k=up[s].size();for(int j=0;j<k;j++)up[s].push_back(up[s][j]+pw[i]);}
  for(int t=0;t<N;t++)if(ok[s%18][t%18]&&ok[s/18%18][t/18%18]&&ok[s/324][t/324])mate3[s].push_back(t);
 }
 for(int l=0;l<3;l++){auto [i,j]=ls[l];
  for(int s=0;s<N;s++){
   int u=s/pw[i]%P,v=s/pw[j]%P,a=A[u],x=B[u],b=A[v],y=B[v];if(x==y)continue;
   for(int h=0;h<4;h++)for(int k=0;k<4;k++){
    if(h==x||k==y)continue;
    int e=(a==3)+(x==3)+(y==3)+(h==3),f=(b==3)+(y==3)+(x==3)+(k==3);
    if(e+f-(x==3)-(y==3)>1||D[u]+e-(a==3)-(x==3)>1||D[v]+f-(b==3)-(y==3)>1)continue;
    if((a==2)+(x==2)+(y==2)+(h==2)>1||(b==2)+(x==2)+(y==2)+(k==2)>1)continue;
    int t=s+(id[x][h][e]-u)*pw[i]+(id[y][k][f]-v)*pw[j];mv[l][s].push_back(t);
   }
  }
 }
}
struct Gen{
 int n,nb[24]{},p[5],ds[24][24]{},ord[24]{},near[24][4]{},used[4]{},col[24]{};
 vector<Port> v;
 void dfs(int i){
  if(i==n+5){Port s;int h=0;for(int j=0;j<5;j++){
   s[j]=id[col[p[j]]][col[n+j]][!!(used[3]&(nb[p[j]]|1<<p[j]))];h=18*h+s[j];}
   if(st[h]!=epoch){st[h]=epoch;v.push_back(s);}return;}
  int x=ord[i];for(int c=0;c<4;c++)if(!(used[c]&near[x][c])){
   col[x]=c;used[c]^=1<<x;dfs(i+1);used[c]^=1<<x;}
 }
 vector<Port> read(){
  int m;cin>>n>>m;while(m--){int a,b;cin>>a>>b;nb[a]|=1<<b;nb[b]|=1<<a;}
  int k=0,V=n+5;for(int x=0;x<n;x++)if(__builtin_popcount((unsigned)nb[x])==2){
   p[k]=x;nb[x]|=1<<(n+k);nb[n+k]=1<<x;k++;}assert(k==5);
  for(int i=0;i<V;i++)for(int j=0;j<V;j++)ds[i][j]=(i==j?0:(nb[i]>>j&1)?1:99);
  for(int k=0;k<V;k++)for(int i=0;i<V;i++)for(int j=0;j<V;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
  int vis=0;for(int i=0;i<V;i++){
   int best=-1,score=-1;for(int j=0;j<V;j++)if(!(vis>>j&1)){
    int s=0;for(int k=0;k<V;k++)if(vis>>k&1)s+=ds[j][k]==1?100:ds[j][k]==2?30:ds[j][k]==3?7:0;
    s=s*4+__builtin_popcount((unsigned)nb[j]);if(s>score){best=j;score=s;}}
   ord[i]=best;vis|=1<<best;
   for(int c=0;c<4;c++)for(int j=0;j<V;j++)if(ds[best][j]<=rad[c])near[best][c]|=1<<j;}
  ++epoch;dfs(0);return move(v);
 }
};
R image(const R&r,int l){
 R t{},v{};each(r,[&](int s){for(int a:mv[l][s])put(t,a);});each(t,[&](int s){for(int a:up[s])put(v,a);});return v;
}
struct Node{R r;int mass;bool live;string w;};
vector<Node> sat(const R &root){
 vector<Node> nodes;
 auto add=[&](const R &s,string w){
  array<R,6> orb{};each(s,[&](int x){for(int p=0;p<6;p++)put(orb[p],pe[p][x]);});int m=size_(s);
  for(auto &v:nodes)if(v.live&&v.mass<=m)for(auto &h:orb)if(sub(v.r,h))return;
  for(auto &v:nodes)if(v.live&&v.mass>=m)for(auto &h:orb)if(sub(h,v.r)){v.live=false;break;}
  nodes.push_back({s,m,true,w});
 };
 for(int l=0;l<3;l++)add(image(root,l),to_string(l));
 for(unsigned i=0;i<nodes.size();i++)if(nodes[i].live){
  auto v=nodes[i];for(int l=0;l<3;l++)add(image(v.r,l),v.w+to_string(l));
  if(nodes.size()>4000)return {};
 }
 nodes.erase(remove_if(nodes.begin(),nodes.end(),[](auto &v){return !v.live;}),nodes.end());
 return nodes;
}
int main(){
 init();vector<vector<Port>> caps;for(int i=0;i<104;i++)caps.push_back(Gen().read());assert(caps[0].size()==1840);
 // Right port orders modulo the six active permutations (tested explicitly below).
 vector<array<int,5>> orders;
 for(int u=0;u<5;u++)for(int v=0;v<5;v++)if(u!=v){
  array<int,5> p;p[3]=u;p[4]=v;int j=0;for(int i=0;i<5;i++)if(i!=u&&i!=v)p[j++]=i;orders.push_back(p);}
 auto start=chrono::steady_clock::now();
 for(int q:{0,1,4,36,103})for(int orient:{0,1}){
  auto p=orders[orient];array<R,324> roots{};
  for(auto s:caps[q]){int a=s[p[0]]+18*s[p[1]]+324*s[p[2]],idle=s[p[3]]+18*s[p[4]];
   put(roots[idle],a);}
  vector<int> h(324);iota(h.begin(),h.end(),0);
  sort(h.begin(),h.end(),[&](int a,int b){return make_pair(size_(roots[a]),-a)>make_pair(size_(roots[b]),-b);});
  vector<char> solved(2080);int ns=0,done=0,dead=0,unfinished=0,largest=0;
  for(int idle:h){
   if(!size_(roots[idle])||done>=20||ns==2080)break;
   auto nodes=sat(roots[idle]);done++;
   if(nodes.empty()){unfinished++;continue;}
   if(nodes[0].mass==0){dead++;continue;}
   largest=max(largest,int(nodes.size()));
   for(int t=0;t<2080;t++)if(!solved[t]){
    auto o=orders[t%20];R accepted{};
    for(auto s:caps[t/20])if(ok[idle%18][s[o[3]]]&&ok[idle/18][s[o[4]]]){
     int a=s[o[0]]+18*s[o[1]]+324*s[o[2]];put(accepted,a);
    }
    R poss{};each(accepted,[&](int a){for(int x:mate3[a])put(poss,x);});
    if(!size_(poss))continue;
    array<R,6> orb{};each(poss,[&](int x){for(int j=0;j<6;j++)put(orb[j],pe[j][x]);});
    bool yes=true;for(auto &v:nodes){for(auto &o:orb)if(!hit(v.r,o)){yes=false;break;}if(!yes)break;}
    if(yes){solved[t]=1;ns++;}
   }
   if(done==1)cout<<"first idle "<<idle<<" initial active signatures "<<size_(roots[idle])<<" antichain "<<nodes.size()<<" closure types "<<ns<<endl;
   if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>200)break;
  }
  cout<<"left cap "<<q<<" ordered idle ports "<<p[3]<<","<<p[4]<<" fixed idle states tried "<<done
      <<" empty-profile witnesses "<<dead<<" incomplete "<<unfinished<<" max basis "<<largest
      <<" all-word oriented right caps "<<ns<<"/2080 (all six active bijections)"<<endl;
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>200)return 0;
 }
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"r.cpp"; e=Path(t)/"r"; s.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(s),"-o",str(e)],check=True)
    subprocess.run([str(e)],input=data,text=True,check=True)
```
