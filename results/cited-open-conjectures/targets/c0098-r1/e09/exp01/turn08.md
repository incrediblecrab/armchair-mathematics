```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import base64, json, subprocess, zlib

# Rebuild the three-ray threshold screen. Keep the remaining profiles and
# the per-level lower bounds, so subsequent searches need no persistent files.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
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
int I[]={0,0,1},J[]={1,2,2},Q[]={1,2,3,4,6,9,12,18,36},K[37][37];
U coset[9][36],extcos[3][9][36],tab[3][5][128],C[37][37];
void init(){
 C[0][0]=1;for(int n=1;n<=36;n++)for(int s=0;s<=n;s++)C[n][s]=C[n-1][s]+(s?C[n-1][s-1]:0);
 int pw[36],inv[37],v[3][2]={{1,0},{0,1},{-1,-1}};
 pw[0]=1;for(int e=1;e<36;e++)pw[e]=2*pw[e-1]%37;
 for(int a=1;a<37;a++)for(int b=1;b<37;b++)if(a*b%37==1)inv[a]=b;
 for(int t=0;t<3;t++)for(int e=0;e<36;e++){
  int i=I[t],j=J[t],x=(74+v[j][0]*pw[e]-v[i][0])%37,y=(74+v[j][1]*pw[e]-v[i][1])%37;
  int s=x?inv[x]*y%37:37,z=(s>=2&&s<=36?s-2:-1);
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
 edges=edge;ns=size;int lo=0;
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
 for(int k=3;k<=5;k++){
  H hh;for(auto&v:shapes)v.clear();gen(k,0,37,hh);
  for(int a=k;3*a<=36;a++)for(int b=a;a+2*b<=36;b++)for(int c=b;a+b+c<=36;c++){
   T d{a,b,c},cap;int E=36-a-b-c;
   for(int i=0;i<3;i++){
    cap[i]=min(E+min(k,d[i]-k+1),36-d[i]-max(d[(i+1)%3],d[(i+2)%3]));
    if(d[i]==k)cap[i]=min(cap[i],gcd(k-1,36));
   }
   for(int x=1;x<=cap[0];x++)for(int y=1;y<=cap[1];y++){
    T n{x,y,37-k-x-y};if(n[2]<1||n[2]>cap[2])continue;
    bool ok=true;
    for(int t=0;t<3;t++){int i=I[t],j=J[t];if((d[i]==d[j]&&n[i]>n[j])||n[i]+n[j]-k>36-d[i]-d[j])ok=false;}
    if(!ok)continue;
    vector<H> v[3];
    for(int i=0;i<3;i++)for(auto&h:shapes[n[i]])if(int(h.size())<=d[i]-k+1&&n[i]-int(h.size())<=E)v[i].push_back(h);
    for(auto&A:v[0])for(auto&B:v[1])for(auto&D:v[2]){
     HS h{A,B,D};
     if((a==b&&x==y&&A>B)||(b==c&&y==n[2]&&B>D))continue;
     auto lb=bounds(k,d,h);
     if(accumulate(lb.begin(),lb.end(),0)>E)continue;
     refine(h,lb);
     if(accumulate(lb.begin(),lb.end(),0)<=E)keep.push_back({k,E,d,h,lb});
    }
   }
  }
 }
}
int main(){
 init();limit=25000;inputs();cerr<<"initial "<<keep.size()<<endl;
 for(int lim:{400000,2500000}){
  limit=lim;memo.clear();
  vector<Row> next;
  for(auto row:keep){refine(row.h,row.lb);if(accumulate(row.lb.begin(),row.lb.end(),0)<=row.E)next.push_back(row);}
  keep.swap(next);int cnt[6]={};for(auto&r:keep)cnt[r.k]++;
  cerr<<"cover cutoff "<<lim<<" surviving k=3,4,5: "<<cnt[3]<<","<<cnt[4]<<","<<cnt[5]<<endl;
 }
 for(auto&r:keep){
  cout<<r.k<<" "<<r.d[0]<<" "<<r.d[1]<<" "<<r.d[2]<<" ";
  for(auto h:r.h){for(int i=0;i<int(h.size());i++)cout<<(i?",":"")<<h[i];cout<<" ";}
  for(int i=0;i<2*r.k-1&&r.lb[i];i++)cout<<(i?",":"")<<r.lb[i];
  cout<<"\n";
 }
}
'''
with TemporaryDirectory() as tmp:
    src=Path(tmp)/"s.cpp"; exe=Path(tmp)/"s"
    src.write_text(cpp)
    subprocess.run(["g++","-O3","-mpopcnt","-std=c++17",str(src),"-o",str(exe)],check=True)
    data=subprocess.check_output([str(exe)],text=True,timeout=258)

rows=[]
for line in data.splitlines():
    f=line.split()
    rows.append([*map(int,f[:4]), *(list(map(int,x.split(","))) for x in f[4:])])
print("survivor budgets:", {k:len({tuple(r[1:4]) for r in rows if r[0]==k}) for k in (3,4,5)})
for k in (3,4,5):
    group=[r for r in rows if r[0]==k]
    print(k,"all fibers singleton:",sum(all(len(h)==1 for h in r[4:7]) for r in group),
          "slack:",sorted(Counter(36-sum(r[1:4])-sum(r[7]) for r in group).items()),
          "examples:",group[:2])
# Delta coding ordered profile records. A portable copy, not a result or certificate.
raw=b""; prev=b""
for r in rows:
    rec=bytes([*r[:4],*(x for h in r[4:] for x in (len(h),*h))])
    common=next((i for i,(a,b) in enumerate(zip(prev,rec)) if a!=b),min(len(prev),len(rec)))
    raw+=bytes((common,len(rec)-common))+rec[common:]
    prev=rec
print("records_b85",base64.b85encode(zlib.compress(raw,9)).decode())
```
