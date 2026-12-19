```python
import subprocess, tempfile, time
from pathlib import Path

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using Row=array<int,12>;
using Profile=array<unsigned,9>; // 20 bits per ordered pair of low-colour distances
using Effect=array<unsigned char,180>;
using PairTab=vector<uint16_t>;
using TripleTab=vector<int>;
using Dist=array<int,3>;
struct Graph{int n,p;Row rows;array<int,3> ports;};
struct Plan{int graph,root,first,child;}; // child is a full-table representative, if already attached
struct Unary{int d;PairTab tab;Plan plan;};
struct Binary{Dist d;TripleTab tab;Plan plan;};
struct Lobe{int seed,unary,child;};
struct VecHash{
 size_t operator()(const PairTab &v)const{
  size_t h=13;for(auto x:v)h=(h^x)*1099511628211ULL;return h;
 }
};
vector<Graph> graphs;
vector<Unary> unary;vector<Binary> binaryops;
array<unordered_map<PairTab,int,VecHash>,4> unids;
map<pair<Dist,TripleTab>,int> binids;
map<Profile,int> ids;
vector<Profile> full;vector<Lobe> plans;
map<Effect,int> eids;vector<Effect> eff;vector<int> representatives;
int radiusv[]={1,1,2,3},v[180][4],sig[180],upd[4][6][180];
unsigned lut[4][20][64];
map<array<int,4>,int> results;map<int,int> triangles;
int failid=-1;
void init(){
 for(int k=0;k<180;k++){
  int z=k;
  for(int c=3;c>=0;c--){v[k][c]=z%(radiusv[c]+2);z/=radiusv[c]+2;}
  sig[k]=3*(v[k][2]==0)+min(2,v[k][3]);
 }
 for(int d=1;d<=3;d++)for(int k=0;k<180;k++)for(int t=0;t<6;t++){
  int a=min(v[k][2],d+1+(t<3)),b=min(v[k][3],d+1+t%3);
  upd[d][t][k]=(k/20)*20+5*a+b;
 }
 for(int d=1;d<=3;d++)for(int h=0;h<20;h++)for(int m=1;m<64;m++)
  lut[d][h][m]=lut[d][h][m&(m-1)]|(1u<<upd[d][__builtin_ctz(m)][h]);
}
int record(Profile S,Lobe plan){
 auto [it,added]=ids.emplace(S,(int)ids.size());int id=it->second;
 if(!added)return id;
 full.push_back(S);plans.push_back(plan);
 vector<int> q;
 for(int k=0;k<180;k++)if(S[k/20]>>(k%20)&1)q.push_back(k);
 Effect E{};int farA=0,farB=0,both=0;
 for(int x:q){
  bool a=v[x][2]>1,b=v[x][3]>2;farA|=a;farB|=b;both|=a&&b;
  for(int k=0;k<180;k++){
   bool ok=true;for(int c=0;c<4;c++)if(v[k][c]+v[x][c]+1<=radiusv[c])ok=false;
   if(ok)E[k]|=1<<sig[x];
  }
 }
 if(eids.emplace(E,(int)eids.size()).second){eff.push_back(E);representatives.push_back(id);}
 int hubs=0;
 for(int omit=0;omit<4;omit++){
  int hub[3],h=0;for(int c=0;c<4;c++)if(c!=omit)hub[h++]=c;
  int forced=0,good=1;
  for(int i=0;i<3;i++){
   bool ok=false,notB=false;
   for(int x:q){
    bool pass=true;
    for(int j=0;j<3;j++)if(v[x][hub[j]]+1+(i!=j)<=radiusv[hub[j]])pass=false;
    if(pass){ok=true;if(v[x][3])notB=true;}
   }
   if(!ok)good=0;
   if(!notB)forced++;
  }
  if(good&&forced<=1)hubs|=1<<omit;
 }
 results[{farA,farB,both,hubs!=0}]++;triangles[hubs]++;
 if(!hubs||(!farA&&!farB))if(failid<0)failid=id;
 return id;
}
void addun(int d,PairTab tab,Plan plan){
 auto &m=unids[d];if(m.emplace(tab,(int)unary.size()).second)
  unary.push_back({d,move(tab),plan});
}
int n,p;Row adj,deg;set<Row> seen;
void bfs(int i,int len,Row order,int used,Row &best){
 if(i==len){
  if(len!=n)return;
  Row s{};for(int a=0;a<n;a++)for(int b=0;b<a;b++)if(adj[order[a]]>>order[b]&1)s[a]|=1<<b;
  best=min(best,s);return;
 }
 int f=adj[order[i]]&~used,start=len;
 for(int k=f;k;k&=k-1)order[len++]=__builtin_ctz(k);
 do{bfs(i+1,len,order,used|f,best);}while(next_permutation(order.begin()+start,order.begin()+len));
}
void gen(int i,Row rem){
 if(i==n){
  Row best,order{};best.fill(32768);
  for(int r=0;r<p;r++){order[0]=r;bfs(0,1,order,1<<r,best);}
  if(best[0]==0)seen.insert(best);
  return;
 }
 vector<pair<int,int>> cells;
 for(int j=i+1;j<n;){
  int k=j+1,mask=(1<<i)-1;
  while(k<n&&deg[k]==deg[j]&&(adj[j]&mask)==(adj[k]&mask))++k;
  cells.emplace_back(j,k);j=k;
 }
 auto take=[&](auto &self,int c,int left)->void{
  if(c==(int)cells.size()){
   if(left)return;
   for(int j=i+1;j<n;j++)if(rem[j]>n-i-2)return;
   gen(i+1,rem);return;
  }
  auto [a,b]=cells[c];int mx=rem[a]?min(left,b-a):0;
  for(int t=0;t<=mx;t++){
   self(self,c+1,left-t);
   if(t<mx){int j=a+t;--rem[j];adj[j]|=1<<i;adj[i]|=1<<j;}
  }
  for(int j=a;j<a+mx;j++){++rem[j];adj[j]^=1<<i;adj[i]^=1<<j;}
 };
 take(take,0,rem[i]);
}
int D[12][12],M[4],banv[12][4],L[3][4][4096];array<int,3> ports;
set<int> joint;
void visit(int i){
 if(i==n){
  int z=0;
  for(int j=0;j<p;j++){
   int q=0;for(int c=0;c<4;c++)q=q*(radiusv[c]+2)+L[j][c][M[c]];
   z=180*z+q;
  }
  joint.insert(z);return;
 }
 for(int c=0;c<4;c++)if(!(M[c]&banv[i][c])){
  M[c]^=1<<i;visit(i+1);M[c]^=1<<i;
 }
}
void block(Row s){
 int dd[12]{};
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)D[i][j]=(i==j?0:30);
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(s[i]>>j&1){D[i][j]=D[j][i]=1;++dd[i];++dd[j];}
 for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)D[i][j]=min(D[i][j],D[i][k]+D[k][j]);
 for(int i=0,t=0;i<n;i++){
  if(dd[i]==2)ports[t++]=i;
  for(int c=0;c<4;c++){banv[i][c]=0;for(int j=0;j<i;j++)if(D[i][j]<=radiusv[c])banv[i][c]|=1<<j;}
 }
 for(int j=0;j<p;j++)for(int c=0;c<4;c++){
  L[j][c][0]=radiusv[c]+1;
  for(int m=1;m<1<<n;m++)L[j][c][m]=min(L[j][c][m&(m-1)],D[ports[j]][__builtin_ctz(m)]);
 }
 joint.clear();visit(0);
 int gi=graphs.size();graphs.push_back({n,p,s,ports});
 for(int r=0;r<p;r++){
  if(p==1){
   Profile S{};for(int k:joint)S[k/20]|=1u<<(k%20);
   record(S,{gi,-1,-1});continue;
  }
  int x=(r+1)%p,y=(r+2)%p;
  auto dist=[&](int a,int b){return min(3,D[ports[a]][ports[b]]);};
  Plan plan{gi,r,x,-1};
  if(p==2){
   PairTab T;for(int k:joint){int q[]={k/180,k%180};T.push_back(180*q[r]+q[x]);}
   sort(T.begin(),T.end());addun(dist(r,x),move(T),plan);
  }else{
   Dist d={dist(r,x),dist(y,x),dist(r,y)};
   TripleTab T;for(int k:joint){int q[]={k/32400,k/180%180,k%180};T.push_back((180*q[r]+q[y])*180+q[x]);}
   sort(T.begin(),T.end());
   if(binids.emplace(make_pair(d,T),(int)binaryops.size()).second)binaryops.push_back({d,move(T),plan});
  }
 }
}
void attachfirst(const Binary &op,int e){
 array<uint64_t,507> bits{};
 const auto &E=eff[e];
 for(int key:op.tab){
  int x=key%180,y=key/180%180,r=key/32400;
  for(int m=E[x];m;m&=m-1){
   int t=__builtin_ctz(m),k=180*upd[op.d[0]][t][r]+upd[op.d[1]][t][y];
   bits[k/64]|=1ULL<<(k%64);
  }
 }
 PairTab tab;
 for(int i=0;i<507;i++)for(uint64_t a=bits[i];a;a&=a-1)tab.push_back(64*i+__builtin_ctzll(a));
 auto pl=op.plan;pl.child=representatives[e];addun(op.d[2],move(tab),pl);
}
void attachlast(int ui,int e){
 const auto &op=unary[ui];const auto &E=eff[e];const auto &T=lut[op.d];
 Profile S{};
 for(int key:op.tab){int r=key/180;S[r/20]|=T[r%20][E[key%180]];}
 record(S,{-1,ui,representatives[e]});
}
vector<pair<int,int>> edges;int orderN;
int copyblock(int g,int r){
 int b=orderN;auto &G=graphs[g];orderN+=G.n;
 for(int i=0;i<G.n;i++)for(int j=0;j<i;j++)if(G.rows[i]>>j&1)edges.emplace_back(b+i,b+j);
 return b+G.ports[r];
}
int build(int id){
 auto a=plans[id];if(a.seed>=0)return copyblock(a.seed,0);
 auto u=unary[a.unary].plan;auto &G=graphs[u.graph];
 int b=orderN,r=copyblock(u.graph,u.root),last=u.first;
 if(u.child>=0){
  edges.emplace_back(b+G.ports[u.first],build(u.child));last=3-u.root-u.first;
 }
 edges.emplace_back(b+G.ports[last],build(a.child));return r;
}
int main(){
 init();
 for(n=3;n<=12;n++)for(p=1;p<=min(3,n);p++)if((3*n-p)%2==0){
  seen.clear();adj.fill(0);deg.fill(3);fill_n(deg.begin(),p,2);
  gen(0,deg);for(auto s:seen)block(s);
 }
 cout<<"start: blocks,full,effects,unary,binary "<<graphs.size()<<" "<<full.size()<<" "<<eff.size()<<" "<<unary.size()<<" "<<binaryops.size()<<endl;
 int oldE=0,oldU=0,rounds=0;
 while(oldE<(int)eff.size()&&failid<0){
  int ne=eff.size();
  for(auto &op:binaryops)for(int e=oldE;e<ne;e++)attachfirst(op,e);
  int nu=unary.size();
  for(int i=0;i<nu&&failid<0;i++)for(int e=(i<oldU?oldE:0);e<ne&&failid<0;e++)attachlast(i,e);
  oldE=ne;oldU=nu;
  cout<<"round "<<++rounds<<": full,effects,unary "<<full.size()<<" "<<eff.size()<<" "<<nu<<endl;
 }
 for(auto [k,num]:results)cout<<"farA farB simultaneous triangle: "<<k[0]<<k[1]<<k[2]<<k[3]<<" "<<num<<"\n";
 for(auto [k,num]:triangles)cout<<"feasible omitted-hub-colour mask "<<k<<" tables "<<num<<"\n";
 if(failid>=0){
  orderN=3;edges={{0,1},{0,2},{1,2}};
  for(int j=0;j<3;j++)edges.emplace_back(j,build(failid));
  cout<<"CANDIDATE "<<orderN;for(auto [i,j]:edges)cout<<" "<<i<<" "<<j;cout<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    w=Path(td);(w/"c.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(w/"c.cpp"),"-o",str(w/"c")],check=True)
    t=time.monotonic()
    try:
        out=subprocess.check_output([str(w/"c")],timeout=260)
        print(out.decode(),end="")
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode(),"TIME LIMIT")
    print("seconds",round(time.monotonic()-t,2))
```
