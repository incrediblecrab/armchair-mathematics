```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations, product
import subprocess

# Resolve the composition of the 335 remaining standalone records. Rebuild
# just their four budgets, without any local capacity or mixed-product cut.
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
using L=array<int,5>;
constexpr U A=(1ULL<<36)-1,X=(1ULL<<35)-1;
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
U bit(int x){return 1ULL<<x;}
U rot(U x,int e){return ((x<<e)|(x>>(36-e)))&A;}
U neg(U x){U z=0;for(;x;x&=x-1)z|=bit((36-idx(x))%36);return z;}
int I[]={0,0,1},J[]={1,2,2},Q[]={1,2,3,4,6,9,12,18,36},K[37][37];
U coset[9][36],mapped[3][9][36],tab[3][5][128],C[37][37];
void init(){
 C[0][0]=1;for(int n=1;n<=36;n++)for(int s=0;s<=n;s++)
  C[n][s]=C[n-1][s]+(s?C[n-1][s-1]:0);
 int inv[37],v[3][2]={{1,0},{0,1},{-1,-1}};
 for(int a=1;a<37;a++)for(int b=1;b<37;b++)if(a*b%37==1)inv[a]=b;
 int pw=1;
 for(int e=0;e<36;e++,pw=2*pw%37)for(int t=0;t<3;t++){
  int i=I[t],j=J[t],x=(74+v[j][0]*pw-v[i][0])%37,y=(74+v[j][1]*pw-v[i][1])%37;
  int z=x?inv[x]*y%37:37;z=(z>=2&&z<=36)?z-2:-1;
  if((z<0)!=(e==18))abort();
  for(int u=0;u<9;u++){
   int c=e%(36/Q[u]);coset[u][c]|=bit(e);if(z>=0)mapped[t][u][c]|=bit(z);
  }
  if(z>=0)for(int m=0;m<128;m++)if(m&(1<<(z%7)))tab[t][z/7][m]|=bit(e);
 }
 for(int x=1;x<=36;x++)for(int y=1;y<=36;y++){
  K[x][y]=36;for(int q:Q)K[x][y]=min(K[x][y],q*((x+q-1)/q+(y+q-1)/q-1));
 }
}
T n;int edges,need[3][9],B;bool live;
U period(U f,int t){
 U z=0;
 for(int u=0;u<9;u++){
  int q=Q[u],c=need[t][u];if(q*c>pc(f))continue;if(!u)return f;
  U g=0;for(int b=0;b<36/q;b++)if((f&coset[u][b])==coset[u][b])g|=coset[u][b];
  if(pc(g)>=q*c)z|=g;
 }
 return z;
}
void test(U m){
 array<U,3> f;
 for(int t=0;t<3;t++){
  if(t==edges){f[t]=A;continue;}
  f[t]=bit(18);for(int i=0;i<5;i++)f[t]|=tab[t][i][(m>>(i*7))&127];
 }
 for(;;){
  auto old=f;
  for(int t=0;t<3;t++)if(!(f[t]=period(f[t],t)))return;
  U inv=neg(f[2]);
  for(int t=0;t<3;t++){
   U g=0;
   for(U x=f[t];x;x&=x-1){
    int e=idx(x);
    U w=t==0?(f[1]&rot(f[2],e)):t==1?(f[0]&rot(inv,e)):(f[1]&rot(f[0],e));
    if(pc(w)>=n[3-I[t]-J[t]])g|=bit(e);
   }
   if(!(f[t]=g))return;
  }
  if(f==old){live=true;return;}
 }
}
void extend(U m,U free,int left){
 if(live)return;
 if(!left){test(m);return;}
 if(pc(free)==left){test(m|free);return;}
 while(pc(free)>=left&&!live){U b=free&-free;free-=b;extend(m|b,free,left-1);}
}
void seeds(int t,int u,int s,int left,U m){
 if(live)return;
 if(!left){if(pc(m)<=B)extend(m,X^m,B-pc(m));return;}
 for(int j=s;j+left<=36/Q[u]&&!live;j++)seeds(t,u,j+1,left-1,m|mapped[t][u][j]);
}
map<array<int,4>,int> memo;
int joint(T size,int e){
 if(e==3)sort(size.begin(),size.end());else if(size[1]>size[2])swap(size[1],size[2]);
 array<int,4> key{size[0],size[1],size[2],e};
 if(auto it=memo.find(key);it!=memo.end())return it->second;
 edges=e;n=size;
 int lo=e==3?max(0,35-max(10,3*(36-n[0]-n[1]-n[2]))):0;
 for(int t=0;t<3;t++){
  int x=n[I[t]],y=n[J[t]];
  for(int u=0;u<9;u++){int q=Q[u];need[t][u]=(x+q-1)/q+(y+q-1)/q-1;}
  if(t<e)lo=max(lo,K[x][y]-1);
 }
 for(B=lo;B<=27;B++){
  U best=~U(0);int p=0;
  for(int t=0;t<e;t++){
   U work=0;
   for(int u=0;u<9;u++){
    int q=Q[u],c=need[t][u],g=36/q,m=q*c;
    if(m>B+1)continue;
    work+=C[g-1][c-1]*C[36-m][B+1-m];
    if(m<=B)work+=C[g-1][c]*C[35-m][B-m];
   }
   if(work<best){best=work;p=t;}
  }
  if(best>2500000)break;
  live=false;
  for(int u=0;u<9&&!live;u++)if(Q[u]*need[p][u]<=B+1)seeds(p,u,0,need[p][u],0);
  if(live)break;
 }
 return memo[key]=B;
}
vector<H> hs[35];
void gen(H&h,int n,int hi){
 if(n)hs[n].push_back(h);
 if(h.size()==3)return;
 for(int a=1;a<=min(32-n,hi);a++){h.push_back(a);gen(h,n+a,a);h.pop_back();}
}
int main(){
 init();H h0;gen(h0,0,32);
 for(T d:{T{3,3,3},T{3,3,4},T{3,3,5},T{3,4,4}}){
  int E=36-d[0]-d[1]-d[2],count[2][2]{};
  for(int x=1;x<=32;x++)for(int y=1;x+y<=33;y++){
   T n{x,y,34-x-y};bool ok=true;
   for(int t=0;t<3;t++)if(d[I[t]]==d[J[t]]&&n[I[t]]>n[J[t]])ok=false;
   if(!ok)continue;
   for(auto&a:hs[x])for(auto&b:hs[y])for(auto&c:hs[n[2]]){
    array<H,3> h{a,b,c};
    if((d[0]==d[1]&&x==y&&a>b)||(d[1]==d[2]&&y==n[2]&&b>c))continue;
    bool ok2=true;
    for(int i=0;i<3;i++)if(int(h[i].size())>d[i]-2)ok2=false;
    if(!ok2)continue;
    bool multi=a.size()+b.size()+c.size()>3;
    L lb{};
    for(int t=0;t<3;t++){
     int i=I[t],j=J[t];
     for(int s=0;s<int(h[i].size());s++)for(int z=0;z<int(h[j].size());z++)
      for(int m=0;m<=s+z;m++)lb[m]=max(lb[m],K[h[i][s]][h[j][z]]-(d[3-i-j]>m));
    }
    if(accumulate(lb.begin(),lb.end(),0)>E)continue;
    count[0][multi]++;
    for(int u=0;u<int(a.size());u++)for(int v=0;v<int(b.size());v++)for(int w=0;w<int(c.size());w++){
     T s{u,v,w},v0{a[u],b[v],c[w]};
     int m=min({u+v,u+w,v+w});
     lb[m]=max(lb[m],joint(v0,3));
     for(int i=0;i<3;i++){
      int j=(i+1)%3,l=(i+2)%3,z=s[i]+min(s[j],s[l]);
      if(z>m)lb[z]=max(lb[z],joint({v0[i],v0[j],v0[l]},2));
     }
    }
    for(int m=3;m>=0;m--)lb[m]=max(lb[m],lb[m+1]);
    if(accumulate(lb.begin(),lb.end(),0)<=E)count[1][multi]++;
   }
  }
  cout<<"d "<<d[0]<<","<<d[1]<<","<<d[2]<<" raw single,multi "<<count[0][0]<<","<<count[0][1]
      <<" refined single,multi "<<count[1][0]<<","<<count[1][1]<<endl;
 }
}
'''
with TemporaryDirectory() as w:
    src=Path(w)/"classify.cpp"; exe=Path(w)/"classify"
    src.write_text(cpp)
    subprocess.run(["g++","-O3","-mpopcnt","-std=c++17",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=240)

# Independent check of both extremal quotient counts from normalized
# differences alone. Print a deterministic representative in field elements.
def measure(H):
    pts=[(x,0) for x in H[0]]+[(0,y) for y in H[1]]+[(-z%37,-z%37) for z in H[2]]
    dirs=set()
    for (x,y),(u,v) in combinations(pts,2):
        a,b=(u-x)%37,(v-y)%37
        dirs.add(b*pow(a,-1,37)%37 if a else 37)
    return sorted(dirs-{0,1,37})
def cosets(q):
    return [sorted(pow(2,e,37) for e in range(s,36,36//q)) for s in range(36//q)]
for n,q,target in [((7,9,18),(9,9,18),27),((10,12,12),(12,12,12),25)]:
    for A,B,C in product(*(cosets(z) for z in q)):
        H=tuple(t[:a] for t,a in zip((A,B,C),n))
        slopes=measure(H)
        if len(slopes)==target:
            print("quotient witness",H,"external slopes",slopes)
            break
    else:
        raise AssertionError((n,q,target))
```
