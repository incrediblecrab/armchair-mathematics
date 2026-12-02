```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Test actual three-ray heights also for the standalone screen, without the
# inherited planar-capacity or affine-product cuts. For a triangle of support
# sizes x,y,z let s=36-x-y-z. Turn 11's completion proof applies whenever
# M >= max(11,3s+1) directions are missing; its 27 completed triples have
# at most ten missing. Thus this triangle costs at least 35-max(10,3s)
# external quotient directions. Apply this at every simultaneous threshold.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
using T=array<int,3>;
using H=vector<int>;
using HS=array<H,3>;
using L=array<int,16>;
constexpr U A=(1ULL<<36)-1,X=(1ULL<<35)-1;
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
U bit(int x){return 1ULL<<x;}
U rot(U x,int n){return ((x<<n)|(x>>(36-n)))&A;}
U neg(U x){U z=0;for(;x;x&=x-1)z|=bit((36-idx(x))%36);return z;}
int I[]={0,0,1},J[]={1,2,2},Q[]={1,2,3,4,6,9,12,18,36},K[37][37],sl[3][36];
U coset[9][36],extcos[3][9][36],tab[3][5][128],C[37][37];
void init(){
 C[0][0]=1;for(int n=1;n<=36;n++)for(int s=0;s<=n;s++)C[n][s]=C[n-1][s]+(s?C[n-1][s-1]:0);
 int pw[36],inv[37],v[3][2]={{1,0},{0,1},{-1,-1}};
 pw[0]=1;for(int e=1;e<36;e++)pw[e]=2*pw[e-1]%37;
 for(int a=1;a<37;a++)for(int b=1;b<37;b++)if(a*b%37==1)inv[a]=b;
 for(int t=0;t<3;t++)for(int e=0;e<36;e++){
  int i=I[t],j=J[t],x=(74+v[j][0]*pw[e]-v[i][0])%37,y=(74+v[j][1]*pw[e]-v[i][1])%37;
  int s=x?inv[x]*y%37:37,z=sl[t][e]=(s>=2&&s<=36?s-2:-1);
  if((z<0)!=(e==18))abort();
  for(int u=0;u<9;u++){
   int c=e%(36/Q[u]);coset[u][c]|=bit(e);if(z>=0)extcos[t][u][c]|=bit(z);
  }
  if(z>=0)for(int m=0;m<128;m++)if(m&(1<<(z%7)))tab[t][z/7][m]|=bit(e);
 }
 for(int x=1;x<=36;x++)for(int y=1;y<=36;y++){
  K[x][y]=36;for(int q:Q)K[x][y]=min(K[x][y],q*((x+q-1)/q+(y+q-1)/q-1));
 }
}
int budget,edges,need[3][9],limit;T ns;bool live;
U permitted(U f,int t){
 U r=0;for(int u=0;u<9;u++){
  int q=Q[u],ng=need[t][u];if(q*ng>pc(f))continue;if(!u)return f;
  U z=0;for(int s=0;s<36/q;s++)if((f&coset[u][s])==coset[u][s])z|=coset[u][s];
  if(pc(z)>=q*ng)r|=z;
 }return r;
}
void test(U m){
 array<U,3> f{};
 for(int t=0;t<3;t++){
  if(t>=edges){f[t]=A;continue;}
  f[t]=bit(18);for(int s=0;s<5;s++)f[t]|=tab[t][s][(m>>(s*7))&127];
 }
 for(;;){
  auto old=f;
  for(int t=0;t<3;t++)if(!(f[t]=permitted(f[t],t)))return;
  U inv=neg(f[2]);
  for(int t=0;t<3;t++){
   U z=0;
   for(U x=f[t];x;x&=x-1){
    int e=idx(x);
    U w=t==0?(f[1]&rot(f[2],e)):t==1?(f[0]&rot(inv,e)):(f[1]&rot(f[0],e));
    if(pc(w)>=ns[3-I[t]-J[t]])z|=bit(e);
   }
   if(!(f[t]=z))return;
  }
  if(old==f){live=true;return;}
 }
}
void extras(U base,U free,int left){
 if(live)return;
 if(!left){test(base);return;}if(pc(free)==left){test(base|free);return;}
 while(pc(free)>=left&&!live){U b=free&-free;free^=b;extras(base|b,free,left-1);}
}
void seeds(int t,int u,int j,int n,U m){
 if(live)return;
 if(!n){if(pc(m)<=budget)extras(m,X^m,budget-pc(m));return;}
 for(int s=j;s+n<=36/Q[u]&&!live;s++)seeds(t,u,s+1,n-1,m|extcos[t][u][s]);
}
map<array<int,4>,int> memo;
int joint(T size,int edge){
 if(edge==3)sort(size.begin(),size.end());else if(size[1]>size[2])swap(size[1],size[2]);
 array<int,4> key{size[0],size[1],size[2],edge};
 if(auto it=memo.find(key);it!=memo.end())return it->second;
 edges=edge;ns=size;int lo=edge==3?max(0,35-max(10,3*(36-ns[0]-ns[1]-ns[2]))):0;
 for(int t=0;t<3;t++){
  int x=ns[I[t]],y=ns[J[t]];
  for(int u=0;u<9;u++){int q=Q[u];need[t][u]=(x+q-1)/q+(y+q-1)/q-1;}
  if(t<edges)lo=max(lo,K[x][y]-1);
 }
 for(budget=lo;budget<=27;budget++){
  U best=~U(0);int seed=0;
  for(int t=0;t<edges;t++){
   U work=0;
   for(int u=0;u<9;u++){
    int q=Q[u],cnt=need[t][u],g=36/q,m=q*cnt;
    if(m>budget+1)continue;
    work+=C[g-1][cnt-1]*C[36-m][budget+1-m];
    if(m<=budget)work+=C[g-1][cnt]*C[35-m][budget-m];
   }
   if(work<best){best=work;seed=t;}
  }
  if(best>U(limit))break;
  live=false;
  for(int u=0;u<9&&!live;u++)if(Q[u]*need[seed][u]<=budget+1)seeds(seed,u,0,need[seed][u],0);
  if(live)break;
 }
 return memo[key]=budget;
}
L bounds(int k,T d,const HS&h){
 L lb{};
 for(int t=0;t<3;t++){
  int i=I[t],j=J[t],l=3-i-j;
  L z{};
  for(int s=0;s<int(h[i].size());s++)for(int a=0;a<int(h[j].size());a++)
   z[s+a]=max(z[s+a],K[h[i][s]][h[j][a]]);
  for(int m=2*k-2;m>=0;m--){z[m]=max(z[m],z[m+1]);lb[m]=max(lb[m],z[m]-(d[l]>=m+1));}
 }return lb;
}
void refine(const HS&h,L&lb){
 for(int a=0;a<int(h[0].size());a++)for(int b=0;b<int(h[1].size());b++)
 for(int c=0;c<int(h[2].size());c++){
  T s{a,b,c},size{h[0][a],h[1][b],h[2][c]};
  int m=min({a+b,a+c,b+c});lb[m]=max(lb[m],joint(size,3));
  for(int i=0;i<3;i++){
   int j=(i+1)%3,l=(i+2)%3,lev=s[i]+min(s[j],s[l]);
   if(lev>m)lb[lev]=max(lb[lev],joint({size[i],size[j],size[l]},2));
  }
 }
 for(int m=14;m>=0;m--)lb[m]=max(lb[m],lb[m+1]);
}
struct Row{int k,E;T d;HS h;L lb;};
vector<Row> keep;
vector<H> shapes[37];
void gen(int k,int n,int hi,H&h){
 if(n)shapes[n].push_back(h);
 if(int(h.size())==k)return;
 for(int x=1;x<=min(37-k-n,hi);x++){h.push_back(x);gen(k,n+x,x,h);h.pop_back();}
}
void inputs(){
 for(int k=3;k<=8;k++){
  H hh;for(auto&v:shapes)v.clear();gen(k,0,37,hh);
  for(int x=1;3*x<=37-k;x++)for(int y=x;x+2*y<=37-k;y++){
   T n{x,y,37-k-x-y};
   for(auto&a:shapes[x])for(auto&b:shapes[y])for(auto&c:shapes[n[2]]){
    if((x==y&&a>b)||(y==n[2]&&b>c))continue;
    HS h{a,b,c};T d;
    int slack=36-3*k+3-a.size()-b.size()-c.size();
    if(slack<0||max({x-int(a.size()),y-int(b.size()),n[2]-int(c.size())})>slack)continue;
    for(int u=0;u<=slack;u++)for(int v=0;u+v<=slack;v++)for(int w=0;u+v+w<=slack;w++){
     T ex{u,v,w};int E=slack-u-v-w;
     for(int i=0;i<3;i++)d[i]=k+h[i].size()-1+ex[i];
     if((a==b&&u>v)||(b==c&&v>w))continue;
     auto lb=bounds(k,d,h);
     if(accumulate(lb.begin(),lb.end(),0)<=E)keep.push_back({k,E,d,h,lb});
    }
   }
  }
 }
}
struct Pattern{array<uint64_t,16> layer{};int internal=0;};
using Pat=array<Pattern,36>;
map<pair<int,pair<H,H>>,Pat> lookup;
const Pat& pattern(int t,const H&a,const H&b){
 auto[it,fresh]=lookup.try_emplace({t,{a,b}});auto&v=it->second;
 if(!fresh)return v;
 int sa=36/(*lower_bound(Q,Q+9,a[0])),sb=36/(*lower_bound(Q,Q+9,b[0]));
 for(int i=0;i<a[0];i++)for(int j=0;j<b[0];j++){
  int w=count_if(a.begin(),a.end(),[&](int n){return n>i;})+
        count_if(b.begin(),b.end(),[&](int n){return n>j;})-1;
  for(int s=0;s<36;s++){
   int z=sl[t][(108+j*sb-i*sa+s)%36];
   if(z<0)v[s].internal=max(v[s].internal,w);
   else for(int m=0;m<w;m++)v[s].layer[m]|=bit(z);
  }
 }
 return v;
}
int main(){
 init();inputs();
 for(int lim:{0,25000,400000,2500000}){
  limit=lim;memo.clear();
  if(lim){
   vector<Row> next;
   for(auto row:keep){refine(row.h,row.lb);if(accumulate(row.lb.begin(),row.lb.end(),0)<=row.E)next.push_back(row);}
   keep.swap(next);
  }
  int cnt[9]={};for(auto&r:keep)cnt[r.k]++;
  cout<<"limit "<<lim<<" standalone profiles k=3..8:";for(int k=3;k<=8;k++)cout<<" "<<cnt[k];cout<<endl;
 }
 int yes[9]{},no[9]{},ex[9]{},geo[9]{};
 map<array<int,4>,pair<int,int>> db;
 for(const Row&r:keep){
  int k=r.k;auto d=r.d;const auto&h=r.h;
  bool g=true;
  for(int i=0;i<3;i++){
   int n=accumulate(h[i].begin(),h[i].end(),0);
   if(d[i]==k&&n>gcd(k-1,36))g=false;
  }
  geo[k]+=g;
  const Pat&ab=pattern(0,h[0],h[1]),&ac=pattern(1,h[0],h[2]),&bc=pattern(2,h[1],h[2]);
  int best=100,bu=-1,bv=-1;
  for(int u=0;u<36;u++)for(int v=0;v<36;v++){
   auto&a=ab[u];auto&b=ac[v];auto&c=bc[(36+v-u)%36];
   if(a.internal>d[2]||b.internal>d[1]||c.internal>d[0])continue;
   int t=0;for(int m=0;m<2*k-1;m++)t+=pc(a.layer[m]|b.layer[m]|c.layer[m]);
   if(t<best){best=t;bu=u;bv=v;}
  }
  T sd=d;sort(sd.begin(),sd.end());auto &p=db[{k,sd[0],sd[1],sd[2]}];p.first++;
  if(best>r.E){no[k]++;continue;}yes[k]++;p.second++;
  if(ex[k]++<3){
   cout<<"EXAMPLE k="<<k<<" d=";for(int i:d)cout<<i<<",";
   cout<<" h=";for(auto &v:h){cout<<"(";for(int a:v)cout<<a<<",";cout<<")";}
   cout<<" E="<<r.E<<" exact weighted bound="<<best<<" shifts=0,"<<bu<<","<<bv<<endl;
  }
 }
 for(int k=3;k<=8;k++)cout<<"k="<<k<<" explicit="<<yes[k]<<" undecided="<<no[k]
                          <<" also satisfy C_k(k) among all remaining="<<geo[k]<<endl;
 for(auto&[d,p]:db){
  cout<<"d";for(int a:d)cout<<" "<<a;cout<<" remaining="<<p.first<<" realized_by_cyclic_intervals="<<p.second<<endl;
 }
}
'''
with TemporaryDirectory() as w:
    src=Path(w)/"pure3.cpp"; exe=Path(w)/"pure3"
    src.write_text(cpp)
    subprocess.run(["g++","-O3","-mpopcnt","-std=c++17",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=265)
```
