```python
from pathlib import Path
import tempfile, subprocess
src=r'''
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
using W=uint64_t;using V=vector<int>;using E=pair<int,int>;using G=vector<E>;using P=vector<V>;
struct Canon{
 int n,a[12][12]{};vector<unsigned char> best;G g;
 void go(P p){
  for(;;){P q;for(auto &h:p){if(h.size()==1){q.push_back(h);continue;}
   map<unsigned,V> b;for(int u:h){unsigned z=0;for(auto &j:p){int t=0;for(int v:j)t+=a[u][v];z=4*z+t;}b[z].push_back(u);}
   for(auto &t:b)q.push_back(t.second);}if(p.size()==q.size())break;p.swap(q);}
  int j=-1;for(int i=0;i<int(p.size());i++)if(p[i].size()>1&&(j<0||p[i].size()<p[j].size()))j=i;
  if(j<0){vector<unsigned char>s;for(int i=0;i<n;i++)for(int k=i;k<n;k++)s.push_back(a[p[i][0]][p[k][0]]);
   if(best.empty()||s<best)best.swap(s);return;}
  for(int v:p[j]){P q=p;q[j].erase(find(q[j].begin(),q[j].end(),v));q.insert(q.begin()+j,V{v});go(q);}
 }
 Canon(int n,const G &h):n(n){for(auto [a,b]:h){this->a[a][b]++;if(a!=b)this->a[b][a]++;}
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
 for(int n=2;n<=N;n+=2){for(auto &g:cur)Core c(n,g);combine(n,n,5,0,0);fprintf(stderr,"done %d\n",n+5);fflush(stderr);if(n==N)break;
 map<vector<unsigned char>,G> nxt;for(auto &g:cur){int m=g.size();for(int i=0;i<m;i++){if(i&&g[i]==g[i-1])continue;
 auto [a,b]=g[i];for(int j=i-1;j<m;j++){if(j>i+1&&g[j]==g[j-1])continue;G h;for(int k=0;k<m;k++)if(k!=i&&(j<=i||j!=k))h.push_back(g[k]);
 if(j<i)h.insert(h.end(),{{a,n},{b,n},{n,n+1},{n+1,n+1}});else if(j==i)h.insert(h.end(),{{a,n},{b,n+1},{n,n+1},{n,n+1}});
 else h.insert(h.end(),{{a,n},{b,n},{g[j].first,n+1},{g[j].second,n+1},{n,n+1}});Canon c(n+2,h);nxt.emplace(move(c.best),move(c.g));}}}
 cur.clear();for(auto &entry:nxt)cur.push_back(move(entry.second));}}
const int TOT=248832;using A=array<int,5>;using B=array<W,4>;using Tab=array<B,51>;
int idx[TOT],orb[TOT],cl[TOT],tr[TOT],rev[TOT],rep[11000],nb,no,pw[]={20736,1728,144,12,1};
B mask_[11000];vector<V> orbs;
int code(int x,int y){return 3*x+y-(y>x);}
int second(int z){int y=z%3;return y+(y>=z/3);}
void init(){
 fill_n(idx,TOT,-1);map<A,int> cls;map<A,int> orbId;
 for(int h=0;h<TOT;h++){
  A z{},xs{};int t=h,ren[4]={-1,-1,-1,-1},next=0;
  for(int i=4;i>=0;i--)z[i]=t%12,t/=12;
  for(int i=0;i<5;i++){int x=z[i]/3;if(ren[x]<0)ren[x]=next++;xs[i]=ren[x];}
  for(int x=0;x<4;x++)if(ren[x]<0)ren[x]=next++;
  cl[h]=cls.emplace(xs,cls.size()).first->second;
  for(int i=0;i<5;i++){int x=z[i]/3,y=second(z[i]);tr[h]=3*tr[h]+code(ren[x],ren[y])%3;rev[h]+=pw[i]*code(y,x);}
  if(idx[h]>=0)continue;
  int b=nb++;rep[b]=h;
  array<int,4> p{0,1,2,3};A least;least.fill(12);
  do{A q;int u=0;for(int i=0;i<5;i++){q[i]=code(p[z[i]/3],p[second(z[i])]);u=u*12+q[i];}
   idx[u]=b;sort(q.begin(),q.end());least=min(least,q);
  }while(next_permutation(p.begin(),p.end()));
  orb[b]=orbId.emplace(least,orbId.size()).first->second;
 }
 assert(cls.size()==51);no=orbId.size();orbs.resize(no);
 for(int b=0;b<nb;b++)orbs[orb[b]].push_back(b);
 // Include all residual palette relabellings within each inside-pattern slice.
 for(int h=0;h<TOT;h++){
  int z[5],t=h;for(int i=4;i>=0;i--)z[i]=t%12,t/=12;
  for(int m=0;m<32;m++){int y=0;for(int i=0;i<5;i++)y=y*12+(z[i]/3)*3+(z[i]%3+1+((m>>i)&1))%3;
   assert(cl[h]==cl[y]);int v=tr[y];mask_[idx[h]][v>>6]|=W(1)<<(v&63);}
 }
 printf("palette box orbits %d, unordered %d\n",nb,no);assert(no<=256);
}
bool intersects(const B&a,const B&b){return (a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3]);}
bool subset(const B&a,const B&b){return !((a[0]&~b[0])|(a[1]&~b[1])|(a[2]&~b[2])|(a[3]&~b[3]));}
int pc(int x){return __builtin_popcount(x);}int lb(int x){return __builtin_ctz(x);}
struct Search{
 int n,k,g[17]{},col[17]{},o[17],ne[17]{},nt[17]{},es[17][3],ts[17][3][2],marks[5][2];Tab tab{};
 Search(const Part&q):n(q.k+5),k(q.k){for(auto [a,b]:q.g){g[a]|=1<<b;g[b]|=1<<a;}
  for(int i=0;i<5;i++){int z=g[k+i];assert(pc(z)==2);marks[i][0]=lb(z);marks[i][1]=lb(z&(z-1));}
  int done=0;for(int h=0;h<n;h++){int hi=-1;for(int v=0;v<n;v++)if(!(done>>v&1)){
   int s=100*pc(done&g[v])+pc(g[v]);for(int z=g[v]&((1<<k)-1);z;z&=z-1){int d=pc(g[lb(z)]&done);s+=d==2?310:d==1?23:0;}if(s>hi)hi=s,o[h]=v;}
   int v=o[h];for(int z=g[v]&done;z;z&=z-1)es[h][ne[h]++]=lb(z);
   for(int z=g[v]&((1<<k)-1);z;z&=z-1){int w=g[lb(z)]&done;if(pc(w)==2){int j=nt[h]++;ts[h][j][0]=lb(w);ts[h][j][1]=lb(w&(w-1));}}
   done|=1<<v;}
 }
 void dfs(int h,int used){if(h==n){int x=0;
  for(int i=0;i<5;i++){int a=col[marks[i][0]],b=col[marks[i][1]],u=col[k+i],f=a==b?a:15^a^b^u;
   x=12*x+code(lb(u),lb(f));}int id=idx[x];B &p=tab[cl[x]];for(int j=0;j<4;j++)p[j]|=mask_[id][j];return;}
  int m=(1<<min(used+1,4))-1;for(int i=0;i<ne[h];i++)m&=~col[es[h][i]];
  for(int i=0;i<nt[h];i++){int a=col[ts[h][i][0]],b=col[ts[h][i][1]];if(a==b)m&=~a;else m&=a|b;}
  for(;m;m&=m-1){int z=m&-m;col[o[h]]=z;dfs(h+1,max(used,lb(z)+1));}}
};
vector<pair<B,Part>> mins;int cnt[13]{},empty_[13]{};
void process(const Part&q){cnt[q.k]++;Search s(q);s.dfs(0,0);
 bool ok=false;for(auto &a:s.tab)for(W v:a)if(v)ok=true;
 if(!ok){empty_[q.k]++;return;}
 // Reverse to the other shore's inside/exterior coordinate system.
 Tab r{};for(int h=0;h<TOT;h++){int y=rev[h];if(s.tab[cl[y]][tr[y]>>6]>>(tr[y]&63)&1)r[cl[h]][tr[h]>>6]|=W(1)<<(tr[h]&63);}
 B good{};for(int i=0;i<no;i++){
  bool ok=true;for(int b:orbs[i])if(!intersects(r[cl[rep[b]]],mask_[b])){ok=false;break;}
  if(ok)good[i>>6]|=W(1)<<(i&63);}
 for(auto &p:mins)if(subset(p.first,good))return;
 mins.erase(remove_if(mins.begin(),mins.end(),[&](auto &p){return subset(good,p.first);}),mins.end());mins.emplace_back(good,q);
}
int main(){init();generate(10);for(int k=0;k<=10;k+=2)printf("n%d total %d empty %d\n",k+5,cnt[k],empty_[k]);
 printf("minimal clauses %zu\n",mins.size());for(auto &e:mins){auto &q=e.second;printf("n%d ",q.k+5);
 for(W w:e.first)printf("%016llx",(unsigned long long)w);printf(" graph");for(auto [a,b]:q.g)printf(" %x%x",a,b);puts("");}}
'''
with tempfile.TemporaryDirectory() as t:
    p=Path(t)
    (p/"s.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],check=True)
```
