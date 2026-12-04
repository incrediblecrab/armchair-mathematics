```python
from pathlib import Path
import tempfile, subprocess, base64, zlib

gen = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using V=vector<int>;using G=vector<pair<int,int>>;using P=vector<V>;
struct Canon{
 int n,a[12][12]{};V best;G g;
 void go(P p){
  for(;;){P q;for(auto &h:p){if(h.size()==1){q.push_back(h);continue;}
   map<unsigned,V>b;for(int u:h){unsigned z=0;for(auto &j:p){int t=0;for(int v:j)t+=a[u][v];z=4*z+t;}b[z].push_back(u);}
   for(auto&t:b)q.push_back(t.second);}if(p.size()==q.size())break;p.swap(q);}
  int j=-1;for(int i=0;i<int(p.size());i++)if(p[i].size()>1&&(j<0||p[i].size()<p[j].size()))j=i;
  if(j<0){V s;for(int i=0;i<n;i++)for(int k=i;k<n;k++)s.push_back(a[p[i][0]][p[k][0]]);
   if(best.empty()||s<best)best.swap(s);return;}
  for(int v:p[j]){P q=p;q[j].erase(find(q[j].begin(),q[j].end(),v));q.insert(q.begin()+j,V{v});go(q);}
 }
 Canon(int n,const G &h):n(n){for(auto [x,y]:h){a[x][y]++;if(x!=y)a[y][x]++;}
  V v(n);iota(v.begin(),v.end(),0);go(P{v});int t=0;for(int i=0;i<n;i++)for(int j=i;j<n;j++,t++)for(int k=0;k<best[t];k++)g.emplace_back(i,j);}
};
struct Part{int k,j;G g;};vector<Part> parts[13][6];void process(const Part&q,bool connected);
void save(Part q){if(q.j==5)process(q,true);else parts[q.k][q.j].push_back(move(q));}
struct Core{
 G g;int n,m,a[12][12]{},id[12][12]{},p[12],o[12],w[18];vector<array<int,18>>acts;
 void aut(int d,int used){if(d==n){array<int,18>b{};for(int i=0;i<m;i++){auto [x,y]=g[i];b[i]=id[p[x]][p[y]]+i-id[x][y];}acts.push_back(b);return;}
  int x=o[d];for(int y=0;y<n;y++)if(!(used>>y&1)&&a[x][x]==a[y][y]){bool ok=true;for(int i=0;i<d;i++)if(a[x][o[i]]!=a[y][p[o[i]]])ok=false;
  if(ok)p[x]=y,aut(d+1,used|(1<<y));}}
 void dec(int d,int s){if(d<m){int lo=g[d].first==g[d].second?2:0;if(d&&g[d]==g[d-1])lo=max({lo,1,w[d-1]});
  for(int z=lo;s+z<=5;z++)w[d]=z,dec(d+1,s+z);return;}
  if(!s)return;for(auto &b:acts){int i=0;while(i<m&&w[i]==w[b[i]])i++;if(i<m&&w[i]>w[b[i]])return;}
  G h;int v=n;for(int i=0;i<m;i++){auto [a,b]=g[i];for(int j=0;j<w[i];j++){h.emplace_back(a,v);a=v++;}h.emplace_back(a,b);}save({n,s,h});}
 Core(int n,G g):g(g),n(n),m(g.size()){for(int i=0;i<m;i++){auto [x,y]=g[i];if(!a[x][y])id[x][y]=id[y][x]=i;a[x][y]++;if(x!=y)a[y][x]++;}
 int used=0;for(int d=0;d<n;d++){int hi=-1;for(int i=0;i<n;i++)if(!(used>>i&1)){int s=a[i][i];for(int j=0;j<d;j++)s+=10*a[i][o[j]];
 if(s>hi)hi=s,o[d]=i;}used|=1<<o[d];}aut(0,0);dec(0,0);}
};
vector<const Part*> stk;
void combine(int K,int k,int j,int first,int index){if(!j){if(k||stk.size()<2)return;G g;int u=0,v=K;
 for(auto s:stk){auto f=[&](int i){return i<s->k?u+i:v+i-s->k;};for(auto [a,b]:s->g)g.emplace_back(f(a),f(b));u+=s->k;v+=s->j;}process({K,5,g},false);return;}
 for(int id=first;id<28;id++){int a=2*(id/4),b=id%4+1;if(a>k||b>j||(j==b&&a!=k)||(a==k&&j>b&&j-b<3))continue;
 auto &v=parts[a][b];for(int i=id==first?index:0;i<int(v.size());i++){stk.push_back(&v[i]);combine(K,k-a,j-b,id,i);stk.pop_back();}}}
void generate(int N){for(int j=3;j<=5;j++){G g;for(int i=0;i<j;i++)g.emplace_back(i,(i+1)%j);save({0,j,g});}
 vector<G> cur{G{{0,1},{0,1},{0,1}},G{{0,0},{0,1},{1,1}}};
 for(int n=2;n<=N;n+=2){for(auto &g:cur)Core c(n,g);combine(n,n,5,0,0);if(n==N)break;
 map<V,G> nxt;for(auto &g:cur){int m=g.size();for(int i=0;i<m;i++){if(i&&g[i]==g[i-1])continue;
 auto [a,b]=g[i];for(int j=i-1;j<m;j++){if(j>i+1&&g[j]==g[j-1])continue;G h;for(int k=0;k<m;k++)if(k!=i&&(j<=i||j!=k))h.push_back(g[k]);
 if(j<i)h.insert(h.end(),{{a,n},{b,n},{n,n+1},{n+1,n+1}});else if(j==i)h.insert(h.end(),{{a,n},{b,n+1},{n,n+1},{n,n+1}});
 else h.insert(h.end(),{{a,n},{b,n},{g[j].first,n+1},{g[j].second,n+1},{n,n+1}});Canon c(n+2,h);nxt.emplace(move(c.best),move(c.g));}}}
 cur.clear();for(auto &entry:nxt)cur.push_back(move(entry.second));}}
'''
search = r'''
constexpr int T=248832,N=10376,L=(N+63)/64;using W=uint64_t;using Bits=array<W,L>;using A=array<int,5>;
int cid[T],rep[N],nr;unsigned short permuted[N][120];
int code(int x,int y){return 3*x+y-(y>x);}
int opp(int d){return d%3+(d%3>=d/3);}
int pc(int z){return __builtin_popcount(z);}int lb(int z){return __builtin_ctz(z);}
A decode(int h){A z;for(int i=4;i>=0;i--)z[i]=h%12,h/=12;return z;}
Bits compat[N];
void init(){
 fill_n(cid,T,-1);
 for(int h=0;h<T;h++)if(cid[h]<0){A z=decode(h);int b=nr++;rep[b]=h;
  array<int,4> p{0,1,2,3};do{int v=0;for(int d:z)v=12*v+code(p[d/3],p[opp(d)]);cid[v]=b;}while(next_permutation(p.begin(),p.end()));}
 assert(nr==N);
 for(int b=0;b<N;b++){A z=decode(rep[b]),p{0,1,2,3,4};int ix=0;
  do{int v=0;for(int i:p)v=v*12+z[i];permuted[b][ix++]=cid[v];}while(next_permutation(p.begin(),p.end()));
  // z encodes (inside, forbidden exterior). For the opposite box choose
  // its inside among my allowed exteriors and its forbidden colour distinct
  // from both inside colours.
  int a[5][4];for(int i=0;i<5;i++){int j=0,x=z[i]/3,f=opp(z[i]);
   for(int y=0;y<4;y++)if(y!=x&&y!=f)for(int e=0;e<4;e++)if(e!=x&&e!=y)a[i][j++]=code(y,e);assert(j==4);}
  for(int i:a[0])for(int j:a[1])for(int k:a[2])for(int l:a[3])for(int m:a[4]){
   int v=cid[(((i*12+j)*12+k)*12+l)*12+m];compat[b][v/64]|=W(1)<<(v%64);}
 }
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)assert(((compat[i][j/64]>>(j%64))^(compat[j][i/64]>>(i%64)))%2==0);
}
struct Search{
 int k,n,g[17]{},c[17]{},o[17],edges[17][3],ne[17]{},tri[17][3][2],nt[17]{},port[5][2]; 
 Search(const Part&q):k(q.k),n(k+5){
  for(auto [x,y]:q.g)g[x]|=1<<y,g[y]|=1<<x;
  for(int i=0;i<5;i++){int z=g[k+i];assert(pc(z)==2);port[i][0]=lb(z);port[i][1]=lb(z&(z-1));}
  int done=0;for(int h=0;h<n;h++){int hi=-1;for(int v=0;v<n;v++)if(!(done>>v&1)){
   int s=100*pc(done&g[v])+pc(g[v]);for(int z=g[v]&((1<<k)-1);z;z&=z-1){int d=pc(g[lb(z)]&done);s+=d==2?310:d==1?23:0;}if(s>hi)hi=s,o[h]=v;}
   int v=o[h];for(int z=g[v]&done;z;z&=z-1)edges[h][ne[h]++]=lb(z);
   for(int z=g[v]&((1<<k)-1);z;z&=z-1){int w=g[lb(z)]&done;if(pc(w)==2){int j=nt[h]++;tri[h][j][0]=lb(w);tri[h][j][1]=lb(w&(w-1));}}
   done|=1<<v;}
 }
 template<class F>bool dfs(int h,int used,F&fn){
  if(h==n){int x=0;for(int i=0;i<5;i++){int a=c[port[i][0]],b=c[port[i][1]],u=c[k+i],f=a==b?a:15^a^b^u;
   x=12*x+code(lb(u),lb(f));}return fn(cid[x]);}
  int m=(1<<min(used+1,4))-1;for(int j=0;j<ne[h];j++)m&=~c[edges[h][j]];
  for(int j=0;j<nt[h];j++){int a=c[tri[h][j][0]],b=c[tri[h][j][1]];if(a==b)m&=~a;else m&=a|b;}
  for(;m;m&=m-1){int z=m&-m;c[o[h]]=z;if(dfs(h+1,max(used,lb(z)+1),fn))return true;}return false;}
};
'''
driver = r'''
struct Item{int sz;Part q;Bits bad;};vector<Item> items;
int cnt[13]{},empty_[13]{},univ[13]{},vis[N],stamp;
void process(const Part&q,bool connected){
 if(!connected)return;
 int k=q.k;cnt[k]++;Search s(q);Bits bad;bad.fill(~W(0));bad.back()=(W(1)<<(N%64))-1;
 int active[L],na=L; iota(active,active+L,0);bool found=false;++stamp;
 auto accept=[&](int b){found=true;if(vis[b]==stamp)return false;vis[b]=stamp;
  int i=0;while(i<na){int w=active[i];if((bad[w]&=~compat[b][w]))i++;else active[i]=active[--na];}return !na;};
 s.dfs(0,0,accept);if(!found){empty_[k]++;return;}if(!na){univ[k]++;return;}
 int sz=0;for(W v:bad)sz+=__builtin_popcountll(v);items.push_back({sz,q,bad});
}
struct Max{Part q;int sz;vector<array<W,2>> align;};
int main(){
 init();generate(10);for(int k=0;k<=10;k+=2)printf("connected n%d total %d empty %d universal-against-every-box %d\n",k+5,cnt[k],empty_[k],univ[k]);
 printf("nonuniversal %zu\n",items.size());fflush(stdout);
 sort(items.begin(),items.end(),[](auto&a,auto&b){return a.sz>b.sz;});
 vector<Max> maxima;int freq[N]{};int passed=0,residual=0;
 // An aligned inclusion Bad(C) subset Bad(P) certifies every join
 // already certified against P. Bound storage, not the soundness of any inclusion.
 for(auto &e:items){
  V bad;for(int w=0;w<L;w++)for(W v=e.bad[w];v;v&=v-1)bad.push_back(64*w+__builtin_ctzll(v));
  sort(bad.begin(),bad.end(),[&](int a,int b){return freq[a]<freq[b];});
  bool ok=false;for(auto &m:maxima){W lo=~W(0),hi=(W(1)<<56)-1;for(int b:bad){lo&=m.align[b][0];hi&=m.align[b][1];if(!(lo|hi))break;}
   if(lo|hi){ok=true;break;}}
  if(ok){passed++;continue;}if(maxima.size()>=750){residual++;continue;}
  Max m{e.q,e.sz,vector<array<W,2>>(N)};for(int b:bad)for(int p=0;p<120;p++){int v=permuted[b][p];m.align[v][p/64]|=W(1)<<(p%64);}
  for(int b=0;b<N;b++)freq[b]+=pc(0)+__builtin_popcountll(m.align[b][0])+__builtin_popcountll(m.align[b][1]);
  maxima.push_back(move(m));
 }
 printf("bad maxima retained %zu inclusions %d overflow %d\n",maxima.size(),passed,residual);
 FILE*f=fopen("kernel","wb");for(auto &m:maxima){auto &q=m.q;fputc(q.k,f);for(auto [a,b]:q.g)fputc(16*a+b,f);}
 fclose(f);
 for(int j=0;j<min(18,(int)maxima.size());j++){auto &m=maxima[j];printf("bad %d n%d edges",m.sz,m.q.k+5);for(auto [a,b]:m.q.g)printf(" %x%x",a,b);puts("");}
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(gen+search+driver)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,check=True)
    blob=zlib.compress((p/"kernel").read_bytes(),9)
    print("kernel compressed bytes",len(blob))
    if len(blob)<8500: print("KERNEL",base64.b64encode(blob).decode())
    for name,s in [('GEN',gen),('SEARCH',search)]:
        print(name,base64.b64encode(zlib.compress(s.encode(),9)).decode())
```
