```python
from pathlib import Path
import tempfile, subprocess, base64, zlib
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;using E=pair<int,int>;using G=vector<E>;using P=vector<V>;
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
struct Part{int k,j;G g;};vector<Part> parts[13][6];void process(const Part &q);
void save(Part q){if(q.j==5)process(q);else parts[q.k][q.j].push_back(move(q));}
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
 for(auto s:stk){auto f=[&](int i){return i<s->k?u+i:v+i-s->k;};for(auto [a,b]:s->g)g.emplace_back(f(a),f(b));u+=s->k;v+=s->j;}process({K,5,g});return;}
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
using W=uint64_t;using B=array<W,4>;using A=array<int,5>;
constexpr int T=248832;int orb[T],orbkey[196];vector<int> oriented[196];
int opp(int z){return z%3+(z%3>=z/3);}
int code(int x,int y){return 3*x+y-(y>x);}
int pc(int z){return __builtin_popcount(z);}int lb(int z){return __builtin_ctz(z);}
bool sub(B a,B b){return !((a[0]&~b[0])|(a[1]&~b[1])|(a[2]&~b[2])|(a[3]&~b[3]));}
bool meet(B a,B b){return (a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3]);}
bool bit(B a,int i){return a[i/64]>>(i%64)&1;}
void put(B&a,int i){a[i/64]|=W(1)<<(i%64);}
int sizeB(B a){int s=0;for(W x:a)s+=__builtin_popcountll(x);return s;}
int cid[T],slice[T],trit[T],reverse_[T],rep[10376],nr;
B expand_[10376];int revslot[51*243];
void init(){
 fill_n(cid,T,-1);fill_n(revslot,51*243,-1);
 map<int,int> ids,ins;
 for(int h=0;h<T;h++){int t=h;A z;for(int i=4;i>=0;i--)z[i]=t%12,t/=12;
  int r[4]={-1,-1,-1,-1},n=0,s=0;
  for(int d:z){int x=d/3;if(r[x]<0)r[x]=n++;s=4*s+r[x];}
  for(int &v:r)if(v<0)v=n++;
  slice[h]=ins.emplace(s,ins.size()).first->second;
  for(int d:z){int x=d/3,y=opp(d);trit[h]=3*trit[h]+code(r[x],r[y])%3;reverse_[h]=12*reverse_[h]+code(y,x);}
  if(cid[h]>=0)continue;
  array<int,4> p{0,1,2,3};int least=1<<24,b=nr++;rep[b]=h;
  do{A q;int v=0;for(int i=0;i<5;i++){int x=p[z[i]/3],y=p[opp(z[i])];v=12*v+code(x,y);q[i]=4*x+y;}
   cid[v]=b;sort(q.begin(),q.end());int f=0;for(int w:q)f=16*f+w;least=min(f,least);
  }while(next_permutation(p.begin(),p.end()));
  auto j=ids.emplace(least,ids.size()).first->second;orbkey[j]=least;oriented[j].push_back(b);
 }
 assert(ids.size()==196&&nr==10376&&ins.size()==51);
 for(int h=0;h<T;h++){int t=h;A z;for(int i=4;i>=0;i--)z[i]=t%12,t/=12;
  int o=0;for(int i=0;i<196;i++)if(find(oriented[i].begin(),oriented[i].end(),cid[h])!=oriented[i].end()){o=i;break;}
  orb[h]=o;
  int y=reverse_[h];revslot[243*slice[h]+trit[h]]=243*slice[y]+trit[y];
  for(int m=0;m<32;m++){int f=0;for(int i=0;i<5;i++)f=12*f+3*(z[i]/3)+(z[i]%3+1+((m>>i)&1))%3;
   put(expand_[cid[h]],trit[f]);}
 }
}
struct Search{
 int k,n,g[17]{},c[17]{},o[17],edges[17][3],ne[17]{},tri[17][3][2],nt[17]{},port[5][2];B avail{};array<B,51> tab{};bool table;
 Search(const Part&q,bool table):k(q.k),n(k+5),table(table){
  for(auto [x,y]:q.g)g[x]|=1<<y,g[y]|=1<<x;
  for(int i=0;i<5;i++){int z=g[k+i];assert(pc(z)==2);port[i][0]=lb(z);port[i][1]=lb(z&(z-1));}
  int done=0;for(int h=0;h<n;h++){int hi=-1;for(int v=0;v<n;v++)if(!(done>>v&1)){
   int s=100*pc(done&g[v])+pc(g[v]);for(int z=g[v]&((1<<k)-1);z;z&=z-1){int d=pc(g[lb(z)]&done);s+=d==2?310:d==1?23:0;}if(s>hi)hi=s,o[h]=v;}
   int v=o[h];for(int z=g[v]&done;z;z&=z-1)edges[h][ne[h]++]=lb(z);
   for(int z=g[v]&((1<<k)-1);z;z&=z-1){int w=g[lb(z)]&done;if(pc(w)==2){int j=nt[h]++;tri[h][j][0]=lb(w);tri[h][j][1]=lb(w&(w-1));}}
   done|=1<<v;}
 }
 void dfs(int h,int used){if(h==n){int x=0;for(int i=0;i<5;i++){int a=c[port[i][0]],b=c[port[i][1]],u=c[k+i];int f=a==b?a:15^a^b^u;
   x=12*x+code(lb(u),lb(f));}put(avail,orb[x]);if(table){auto &dst=tab[slice[x]],&src=expand_[cid[x]];for(int j=0;j<4;j++)dst[j]|=src[j];}return;}
  int m=(1<<min(used+1,4))-1;for(int j=0;j<ne[h];j++)m&=~c[edges[h][j]];
  for(int j=0;j<nt[h];j++){int a=c[tri[h][j][0]],b=c[tri[h][j][1]];if(a==b)m&=~a;else m&=a|b;}
  for(;m;m&=m-1){int z=m&-m;c[o[h]]=z;dfs(h+1,max(used,lb(z)+1));}}
 B universal(){array<B,51> rev{};for(int j=0;j<51*243;j++){int t=revslot[j];assert(t>=0);if(bit(tab[t/243],t%243))put(rev[j/243],j%243);}
  B good{};for(int i=0;i<196;i++){bool all=true;for(int b:oriented[i])if(!meet(rev[slice[rep[b]]],expand_[b])){all=false;break;}if(all)put(good,i);}return good;}
};
vector<B> allcaps,mins;vector<pair<B,int>> train;
int count_[13]{},empty_[13]{},skipS=0;
void process(const Part&q){
 int k=q.k;count_[k]++;
 // Train the sufficient test on small shores; no S versus order-17 join here.
 Search s(q,k<=8);s.dfs(0,0);if(sizeB(s.avail)==0){empty_[k]++;return;}
 if(k==4){bool ind=true;set<pair<int,int>> adj;for(auto [x,y]:q.g)if(x>=4&&y>=4)ind=false;
  if(ind){for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if((s.g[i]>>j&1)||(s.g[i]&s.g[j]&~15))adj.emplace(i,j);
   if(adj.size()==6){skipS++;return;}}}
 allcaps.push_back(s.avail);
 if(k<=8)train.emplace_back(s.universal(),k);
 for(B a:mins)if(sub(a,s.avail))return;
 mins.erase(remove_if(mins.begin(),mins.end(),[&](B a){return sub(s.avail,a);}),mins.end());mins.push_back(s.avail);
}
int main(){init();generate(10);assert(skipS==1);
 for(int k=0;k<=10;k+=2)printf("order %d total %d empty %d\n",k+5,count_[k],empty_[k]);
 map<int,int> hist;for(B a:mins)hist[sizeB(a)]++;printf("cap intrinsic box clauses %zu; size histogram",mins.size());for(auto [k,v]:hist)printf(" %d:%d",k,v);puts("");
 int pass[13]{},fail[13]{};map<int,int> bad;
 for(auto [u,k]:train){bool ok=true;for(B m:mins)if(!meet(m,u)){ok=false;break;}
  if(ok)pass[k]++;else{fail[k]++;int rem=0;for(B a:allcaps)rem+=!meet(a,u);bad[rem]++;}}
 for(int k=0;k<=8;k+=2)printf("training order %d all caps certified %d residual %d\n",k+5,pass[k],fail[k]);
 printf("residual cap counts (first 25 bins)");int j=0;for(auto [k,v]:bad)if(j++<25)printf(" %d:%d",k,v);puts("");
 // The following short clauses suffice, though truncation can lose positive certificates.
 // Choose a hitting set of minimum clauses favouring types accepted by many training shores.
 B hit{};for(;;){int best=-1;long long high=0;
  for(int i=0;i<196;i++){int a=0,b=0;for(B m:mins)if(!meet(m,hit)&&bit(m,i))a++;
   for(auto x:train)b+=bit(x.first,i);long long f=(long long)a*(100+b);if(f>high)high=f,best=i;}
  if(best<0)break;put(hit,best);}
 printf("sufficient single hitting set (%d):",sizeB(hit));for(int i=0;i<196;i++)if(bit(hit,i))printf(" %05x",orbkey[i]);puts("");
 sort(mins.begin(),mins.end());FILE*f=fopen("clauses","wb");for(int k:orbkey)fwrite(&k,4,1,f);
 for(B a:mins)fwrite(a.data(),8,4,f);fclose(f);
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","s.cpp","-o","s"],cwd=p,check=True)
    subprocess.run(["./s"],cwd=p,check=True)
    blob=zlib.compress((p/"clauses").read_bytes(),9)
    print("clause certificate bytes",len(blob))
    if len(blob)<=6000: print(base64.b64encode(blob).decode())
```
