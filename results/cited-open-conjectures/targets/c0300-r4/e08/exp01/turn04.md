```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import base64, zlib, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t; using B=uint8_t;
int pc(U x){return __builtin_popcountll(x);}
int ix(U x){return __builtin_ctzll(x);}
U bit(int i){return U(1)<<i;}
struct G{
 B n=4,d[16]{},a[16][16]{};
 int pos(int u,int v)const{for(int j=0;j<d[u];j++)if(a[u][j]==v)return j;abort();}
 void ins(int u,int j,int v){memmove(a[u]+j+1,a[u]+j,d[u]-j);a[u][j]=v;d[u]++;}
};
using Ord=array<B,16>;
string canon(const G&g,vector<Ord>*os=nullptr){
 int md=*min_element(g.d,g.d+g.n);U best=~U(0);int roots[192],nr=0;
 for(int u=0;u<g.n;u++)if(g.d[u]==md)for(int j=0;j<md;j++)for(int s:{1,-1}){
  U sig=0;int t=j;
  for(int z=0;z<md;z++){sig=(sig<<4)+g.d[g.a[u][t]];t+=s;if(t<0)t+=md;if(t==md)t=0;}
  if(sig<best){best=sig;nr=0;}if(sig==best)roots[nr++]=(u*16+j)*2+(s<0);
 }
 string key;
 for(int r=0;r<nr;r++){
  int z=roots[r],u=z/32,s=(z&1)?-1:1,first[16]{};Ord o{};B rank[16];memset(rank,255,16);
  o[0]=u;rank[u]=0;first[0]=(z/2)%16;int n=1,len=0;char buf[128];
  for(int i=0;i<n;i++){
   int v=o[i],j=first[i],dv=g.d[v];buf[len++]=dv;
   for(int h=0;h<dv;h++){int w=g.a[v][j];if(rank[w]==255){o[n]=w;rank[w]=n;first[n++]=g.pos(w,v);}
    buf[len++]=rank[w];j+=s;if(j<0)j+=dv;if(j==dv)j=0;}
  }
  assert(n==g.n);int cmp=key.empty()?-1:memcmp(buf,key.data(),len);
  if(cmp<0){key.assign(buf,len);if(os)os->clear();}if(cmp<=0&&os)os->push_back(o);
 }return key;
}
const int expected[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722};
vector<G> gen(int stop){
 G g;int a[4][3]={{1,2,3},{0,3,2},{0,1,3},{0,2,1}};
 for(int v=0;v<4;v++){g.d[v]=3;copy(a[v],a[v]+3,g.a[v]);}
 vector<G>L{g};
 for(int n=4;n<stop;n++){
  unordered_set<string> seen;seen.reserve(expected[n+1]*5/4);
  vector<G>N;N.reserve(expected[n+1]);
  for(const G&p:L)for(int k=3;k<=5;k++){
   int low=0;for(int u=0;u<n;u++)if(p.d[u]<k)low|=1<<u;
   for(int v=0;v<n;v++)if(p.d[v]+4>=2*k)for(int i=0;i<p.d[v];i++){
    auto at=[&](int j){return int(p.a[v][(i+j)%p.d[v]]);};
    int a=at(0),b=at(k-2);
    if((k==3&&(v>a||v>b))||(low&~((1<<v)|(1<<a)|(1<<b)))||p.d[a]+1<k||p.d[b]+1<k)continue;
    G h=p;int x=h.n++;h.ins(a,h.pos(a,v),x);h.ins(b,h.pos(b,v)+1,x);
    for(int j=1;j<k-2;j++){int w=at(j);h.a[w][h.pos(w,v)]=x;}
    for(int j=0;j<=k-2;j++)h.a[x][h.d[x]++]=at(j);
    h.a[x][h.d[x]++]=v;h.d[v]=0;h.a[v][h.d[v]++]=a;h.a[v][h.d[v]++]=x;
    for(int j=k-2;j<p.d[v];j++)h.a[v][h.d[v]++]=at(j);
    if(seen.emplace(canon(h)).second)N.push_back(h);
   }
  }
  L.swap(N);assert(int(L.size())==expected[n+1]);
 }return L;
}
struct K{
 int n,m=0,k,tri=0,hit[48]{},ends[48][2]{},p[48][2]{},adj[26][3]{},ei[26][3]{};
 U inc[16]{},as[48]{},ad[48]{};
 vector<U> two[48],three[48];vector<array<B,48>> aut;
 K(const G&g):n(g.n),k(2*n-4){
  int num[16][16]{};vector<array<int,3>> faces;
  for(int i=0;i<n;i++){
   if(g.d[i]==3)tri|=1<<i;
   for(int j=0;j<g.d[i];j++){int a=g.a[i][j],b=g.a[i][(j+1)%g.d[i]];if(i<a&&i<b)faces.push_back({i,min(a,b),max(a,b)});}
   for(int b=i+1;b<n;b++)if(find(g.a[i],g.a[i]+g.d[i],b)!=g.a[i]+g.d[i]){
    int e=m++;num[i][b]=num[b][i]=e;ends[e][0]=i;ends[e][1]=b;inc[i]|=bit(e);inc[b]|=bit(e);}
  }
  sort(faces.begin(),faces.end());assert(int(faces.size())==k);int deg[26]{};
  for(int e=0;e<m;e++){
   int a=ends[e][0],b=ends[e][1],ct=0;
   for(int j=0;j<k;j++)if(binary_search(faces[j].begin(),faces[j].end(),a)&&binary_search(faces[j].begin(),faces[j].end(),b)){assert(ct<2);p[e][ct++]=j;}
   assert(ct==2);int u=p[e][0],v=p[e][1];ei[u][deg[u]]=ei[v][deg[v]]=e;adj[u][deg[u]++]=v;adj[v][deg[v]++]=u;
   hit[e]=tri&((1<<a)|(1<<b));as[e]=ad[e]=(bit(m)-1)&~(inc[a]|inc[b]);
   for(int t:{a,b}){int j=g.pos(t,a+b-t),d=g.d[t];
    as[e]|=bit(num[t][g.a[t][(j+1)%d]])|bit(num[t][g.a[t][(j+d-1)%d]]);}
  }
  for(int e=0;e<m;e++){
   int u=p[e][0],v=p[e][1];for(int i=0;i<3;i++)for(int j=0;j<3;j++){
    int c=adj[u][i],d=adj[v][j];if(c==v||d==u)continue;
    U z=bit(ei[u][i])|bit(ei[v][j]);if(c==d)two[e].push_back(z);
    else for(int t=0;t<3;t++)if(adj[c][t]==d)three[e].push_back(z|bit(ei[c][t]));
   }
  }
  vector<Ord> order;canon(g,&order);for(size_t j=1;j<order.size();j++){
   int pi[16];for(int i=0;i<n;i++)pi[order[0][i]]=order[j][i];
   array<B,48>P{};for(int e=0;e<m;e++)P[e]=num[pi[ends[e][0]]][pi[ends[e][1]]];aut.push_back(P);}
 }
 int ub(int e,U s,U t)const{
  bool dbl=t&bit(e);for(U z:two[e])if(dbl?!(z&(s|t)):(!(z&t)&&pc(z&s)==1))return 2;
  if(!dbl)for(U z:three[e])if(!(z&(s|t)))return 2;return 3;
 }
 U img(U z,const array<B,48>&p)const{U q=0;for(;z;z&=z-1)q|=bit(p[ix(z)]);return q;}
 template<class F> void rec(U s,U t,int missing,int need,U S,U T,F&fn)const{
  if(!need){if(missing)return;for(auto&p:aut){U z=img(T,p);if(z<T||(z==T&&img(S,p)<S))return;}fn(S,T);return;}
  if(pc(missing)>2*need||pc(s)+pc(t)<need)return;
  U opts=missing?s&inc[ix(missing)]:s;while(opts){
   U b=opts&-opts;opts-=b;int e=ix(b);bool twice=t&b;s&=~b;t&=~b;
   rec(s&as[e],t&ad[e],missing&~hit[e],need-1,S|b,T,fn);
   if(twice&&need>=2)rec(s&ad[e],t&ad[e],missing&~hit[e],need-2,S,T|b,fn);
  }
 }
};
int reach[6][256],pal[8],thin[256];
void init(){
 for(int i=0;i<8;i++)pal[i]=((7<<i)|(7>>(8-i)))&255;
 for(int z=0;z<256;z++){int a=z;while(pc(a)>3)a&=a-1;thin[z]=a;}
 for(int i=0;i<8;i++)for(int j=0;j<8;j++){
  int h=pc(pal[i]&pal[j]);bool ok[]={h==0,h>=1,h<=2,h==3,h==2,h==1};
  for(int t=0;t<6;t++)if(ok[t])reach[t][1<<i]|=1<<j;
 }
 for(auto&r:reach)for(int z=1;z<256;z++)r[z]=r[z&-z]|r[z&(z-1)];
}
struct Q{
 const K&g;U S,T;int e,u,v,upper,steps=0;B typ[48]{};array<B,26>sol{};
 Q(const K&gg,U s,U t):g(gg),S(s),T(t){
  e=ix(s|t);u=g.p[e][0];v=g.p[e][1];upper=g.ub(e,s,t);
  for(;s;s&=s-1)typ[ix(s)]=1;for(;t;t&=t-1)typ[ix(t)]=2;
  typ[e]=T&bit(e)?(upper==3?0:5):(upper==3?3:4);
 }
 bool dfs(array<B,26> dom,unsigned q){
  if(++steps>80)return false;
  while(q){int v=ix(q);q&=q-1;for(int j=0;j<3;j++){
   int w=g.adj[v][j],z=dom[w]&reach[typ[g.ei[v][j]]][dom[v]];
   if(z==dom[w])continue;if(!z)return false;dom[w]=z;q|=1U<<w;}}
  int best=9,v=-1;for(int w=0;w<g.k;w++){int h=pc(dom[w]);if(h>1&&h<best){best=h;v=w;if(h==2)break;}}
  if(v<0){sol=dom;return true;}for(int z=dom[v];z&&steps<80;z&=z-1){dom[v]=z&-z;if(dfs(dom,1U<<v))return true;}return false;
 }
 bool solve(){array<B,26>d;d.fill(255);d[u]=1;d[v]=reach[typ[e]][1]&31;return dfs(d,(1U<<u)|(1U<<v));}
 U verify(bool show){
  int C[26]{},k=g.k,x=-1,nu=-1,nv=-1;array<pair<int,int>,40>E;int ne=0;
  auto edge=[&](int a,int b){assert(!(C[a]&C[b]));E[ne++]={a,b};};
  for(int i=0;i<k;i++){assert(pc(sol[i])==1);C[i]=pal[ix(sol[i])];}
  for(int f=0;f<g.m;f++){
   int a=g.p[f][0],b=g.p[f][1],A=C[a],B=C[b];if(S&bit(f)){
    int y=k++;C[y]=thin[255&~(A|B)];edge(a,y);edge(y,b);if(f==e){x=y;nu=a;nv=b;}
   }else if(T&bit(f)){
    int y=k++,z=k++,c=A&~B,free=255&~(A|B);
    while(pc(c)<3){int j=free&-free;assert(j);free-=j;c|=j;}
    C[z]=c;C[y]=thin[255&~(A|c)];edge(a,y);edge(y,z);edge(z,b);if(f==e){x=y;nu=a;nv=z;}
   }else edge(a,b);
  }
  assert(k==26&&x>=0&&pc(C[nu]&C[nv])==upper&&pc(255&~(C[nu]|C[nv]))==2+upper);
  U h=0;for(int c:C){assert(pc(c)==3);h=h*257+c;}
  if(show){cout<<"EXAMPLE x "<<x<<" uv "<<nu<<" "<<nv<<" p "<<upper<<"/8 edges ";for(int j=0;j<ne;j++)cout<<E[j].first<<"-"<<E[j].second<<",";
   cout<<" palette_hex "<<hex;for(int c:C)cout<<c<<",";cout<<dec<<endl;}return h;
 }
};
int main(int argc,char**argv){
 init();int d=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),n=15-d/2;double limit=atof(argv[4]);
 auto ts=chrono::steady_clock::now();auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-ts).count();};
 vector<G>L=gen(n);U hist[4]{},miss=0,nh=0,cap=0;int id=lo;
 for(;id<hi&&id<int(L.size())&&sec()<limit;id++){
  const G&g=L[id];int tr=count(g.d,g.d+n,3);if(tr>2*d||2*d>2*n+tr)continue;
  K k(g);auto fn=[&](U s,U t){Q q(k,s,t);if(q.solve()){nh+=q.verify(hist[q.upper]==0&&id==lo);hist[q.upper]++;}
   else{if(!miss)cout<<"FIRST_UNRESOLVED d,id,s,t "<<d<<","<<id<<","<<s<<","<<t<<endl;miss++;cap+=q.steps>=80;}};
  k.rec(bit(k.m)-1,bit(k.m)-1,k.tri,d,0,0,fn);
 }
 cout<<"BATCH d="<<d<<" kernel_range=["<<lo<<","<<id<<") p=1/4:"<<hist[2]<<" p=3/8:"<<hist[3]<<" not_certified:"<<miss
 <<" of_which_budget_hits:"<<cap<<" distribution_checksum:"<<nh<<" seconds:"<<sec()<<endl;
}
'''
print("PORTABLE_SOURCE_Z85", base64.b85encode(zlib.compress(src.encode(),9)).decode(), flush=True)
with TemporaryDirectory(dir=".") as name:
    w = Path(name)
    (w/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","s.cpp","-o","s"],cwd=w,check=True)
    t = monotonic()
    for d,hi,limit in ((2,339722,115),(8,1249,70),(4,49566,40),(6,7595,40)):
        subprocess.run(["./s",str(d),"0",str(hi),str(limit)],cwd=w,timeout=limit+10,check=True)
    print("Elapsed seconds",round(monotonic()-t,1))
```
