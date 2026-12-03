```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, itertools, math
import numpy as np
import networkx as nx

# First print a directly checkable certificate on the most polarized b=33
# histogram. The same selection works for every assignment of the 108 label bits.
A=np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]],dtype=int)
H11=[0,1,2,5,6,7,10,11,12,15,20]
L7=[3,4,8,13,16,19,24]
M=np.zeros((5,5),dtype=int)
M.flat[H11]=15
M.flat[L7]=3
C=M//2
sub=np.array([[(i>>k)&1 for k in range(5)] for i in range(32)])
def margins(q):
    out=[]
    for a in range(q):
        p=[v*a%q for v in (-1,1,1,1,-2)]
        n=6-sum(p)//q
        for bars in itertools.combinations(range(n+4),4):
            t=(-1,)+bars+(n+4,)
            out.append([p[k]+q*(t[k+1]-t[k]-1) for k in range(5)])
    return np.array(sorted(out,key=lambda v:sum(x*x for x in v)))
m=margins(8)
v=m@sub.T
cap=sub@C@sub.T
def example():
    for i,r in enumerate(v):
        if np.any(r>cap[:,31]):continue
        ix=np.flatnonzero((v<=(48-r[:,None]+cap).min(axis=0)).all(axis=1))
        if not len(ix):continue
        G=nx.DiGraph()
        for k in range(5):
            G.add_edge(10,k,capacity=int(m[i,k]))
            G.add_edge(5+k,11,capacity=int(m[ix[0],k]))
            for j in range(5):G.add_edge(k,5+j,capacity=int(C[k,j]))
        val,F=nx.maximum_flow(G,10,11)
        assert val==48
        X=np.array([[2*F[k][5+j] for j in range(5)] for k in range(5)])
        V=np.r_[X.sum(axis=1)@A,X.sum(axis=0)@A]
        assert X.sum()==96 and np.all(X<=M) and not np.any(X%2) and not np.any(V%16)
        print("EXPLICIT",M.tolist(),X.tolist(),V.tolist(),
              math.prod(math.comb(int(a),int(b)) for a,b in zip(M.flat,X.flat)),flush=True)
        return
    raise AssertionError
example()

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint32_t;using V=array<short,32>;using Mat=array<V,32>;
using Cl=chrono::steady_clock;
const U ALL=(1u<<25)-1;
int pc(U x){return __builtin_popcount(x);}
U rect[1024],tr[5][32];
vector<V> bank[2][5];
void init(){
 for(int i=0;i<32;i++)for(int j=0;j<32;j++)
  for(int a=0;a<5;a++)if(i>>a&1)rect[32*i+j]|=U(j)<<(5*a);
 for(int i=0;i<5;i++)for(int v=0;v<32;v++)for(int j=0;j<5;j++)
  if(v>>j&1)tr[i][v]|=1u<<(5*j+i);
 for(int mode=0;mode<2;mode++)for(int b=0;b<5;b++){
  int q=8<<mode;
  for(int a=0;a<q;a++){
   if(b==4&&a!=0&&2*a!=q)continue;
   array<int,5> p;
   for(int i=0;i<5;i++)p[i]=((i==4?-2:i==b?-1:1)*a+2*q)%q;
   auto f=[&](auto&&self,int i,int left)->void{
    if(i==5){if(!left){V v={};for(int m=1;m<32;m++)v[m]=v[m&(m-1)]+p[__builtin_ctz(m)];bank[mode][b].push_back(v);}return;}
    int t=p[i];for(int k=t;k<=left;k+=q){p[i]=k;self(self,i+1,left-k);}p[i]=t;
   };f(f,0,6*q);
  }
  auto &z=bank[mode][b];stable_sort(z.begin(),z.end(),[](auto&x,auto&y){
   int s=0;for(int i=1;i<=16;i*=2)s+=x[i]*x[i]-y[i]*y[i];return s<0;
  });
 }
}
vector<pair<U,int>> orbits(int n){
 vector<unsigned char> seen(1u<<25);vector<pair<U,int>> out;
 for(U x=(1u<<n)-1;x<=ALL;){
  if(!seen[x]){
   vector<U> st={x};seen[x]=1;int wt=0;
   while(st.size()){
    U y=st.back();st.pop_back();++wt;
    auto put=[&](U z){if(!seen[z]){seen[z]=1;st.push_back(z);}};
    for(int i=0;i<3;i++){
     U t=((y>>(5*i))^(y>>(5*i+5)))&31;put(y^(t<<(5*i))^(t<<(5*i+5)));
     t=((y>>i)^(y>>(i+1)))&0x108421u;put(y^(t<<i)^(t<<(i+1)));
    }
    U z=0;for(int i=0;i<5;i++)z|=tr[i][(y>>(5*i))&31];put(z);
   }out.push_back({x,wt});
  }
  U t=x&-x,z=x+t;x=z+(((x^z)/t)>>2);
 }return out;
}
struct Block{U m;int a,u;}; // a active light cells, u upgraded active cells
struct Search{
 U H;int mode,b,h,T,d,lim,local;long long nodes=0,leaves=0,unresolved=0;
 Cl::time_point end;bool timed=false;
 V row,col;
 bool pairOK(const Mat&c,int x,int y){
  const V* cols[1200];int nc=0;
  for(auto &v:bank[mode][y]){
   int bad=0;for(int j=0;j<32;j++)bad|=v[j]>c[31][j];
   if(!bad)cols[nc++]=&v;
  }
  if(!nc)return false;
  V rm;for(int i=0;i<32;i++)rm[i]=c[i][31];
  for(auto &r:bank[mode][x]){
   int bad=0;for(int i=0;i<32;i++)bad|=r[i]>rm[i];if(bad)continue;
   V bd;bd.fill(T);
   for(int i=1;i<32;i++){
    short k=T-r[i];if(k==T)continue;
    for(int j=0;j<32;j++)bd[j]=min<short>(bd[j],k+c[i][j]);
   }
   for(int k=0;k<nc;k++){
    auto &v=*cols[k];int fail=0;for(int j=0;j<32;j++)fail|=v[j]>bd[j];
    if(!fail){row=r;col=v;return true;}
   }
  }return false;
 }
 bool dfs(vector<Block>&g,unsigned need){
  if(++local>lim)return false;
  if((++nodes&31)==0&&Cl::now()>end)timed=true;
  if(timed)return false;
  Mat low={},mid={}; short zmin[1024]={},umin[1024]={};
  short zmean[1024]={},umean[1024]={};
  int zH[1024];for(int k=0;k<1024;k++)zH[k]=pc(rect[k]&H);
  for(auto p:g){
   U l=p.m&~H,hh=p.m&H;int n=pc(l),nh=pc(hh),s=nh+p.a;
   for(int k=0;k<1024;k++){
    int x=pc(rect[k]&hh),y=pc(rect[k]&l);
    int z=x+max(0,p.a-(n-y));zmin[k]+=z;umin[k]+=max(0,p.u-(s-z));
    int ez=32*x+(n?32*p.a*y/n:0);zmean[k]+=ez;umean[k]+=s?ez*p.u/s:0;
   }
  }
  for(int k=0;k<1024;k++){
   int z=zmin[k],bb=2*zH[k]+umin[k];
   low[k>>5][k&31]=mode?max(z,4*bb+max(0,3*z-d)):z+2*bb;
   int eb=64*zH[k]+umean[k];
   mid[k>>5][k&31]=mode?(4*eb+3*zmean[k])/32:(2*eb+zmean[k])/32;
  }
  if(pairOK(low,4,4)){++leaves;return true;}
  int ori=-1;
  for(int k=0;k<16;k++)if(need>>k&1){
   if(!pairOK(low,k/4,k%4)){ori=k;break;}
   need^=1u<<k;
  }
  if(ori<0){++leaves;return true;}
  bool got=pairOK(mid,ori/4,ori%4);
  if(!got){
   for(int delta:{2,4,8,16,32}){
    for(auto &v:mid)for(auto &u:v)u+=delta;
    if(pairOK(mid,ori/4,ori%4)){got=true;break;}
   }
  }
  assert(got);
  int cut=-1,which=-1;double best=-1;
  // Split a block at an obstructing rectangle. All cardinality branches are exact.
  auto consider=[&](int k,int gap){
   for(int j=0;j<(int)g.size();j++){
    Block p=g[j];U x=rect[k]&p.m,y=p.m^x;if(!x||!y)continue;
    int hx=pc(x&H),hy=pc(y&H),nx=pc(x&~H),ny=pc(y&~H);
    int al=max(0,p.a-ny),au=min(nx,p.a);
    int ul=max(0,p.u-(hy+p.a-al)),uu=min(p.u,hx+au);
    int width=(mode?3:1)*(au-al)+(mode?4:2)*(uu-ul);
    if(!width)continue;
    int cost=(1+au-al)*(1+uu-ul);
    double sc=double(gap)*min(gap,width)/(1.0+cost);
    if(sc>best){best=sc;cut=k;which=j;}
   }
  };
  for(int i=1;i<32;i++)for(int j=1;j<32;j++){
   int gap=row[i]+col[j]-T-low[i][j];if(gap>0)consider(32*i+j,gap);
  }
  if(which<0){
   for(int k=0;k<25;k++)consider(32*(1<<(k/5))+(1<<(k%5)),1);
   if(which<0){++unresolved;return false;} // D still unfixed; not a zero-count claim
  }
  Block p=g[which];U x=rect[cut]&p.m,y=p.m^x;
  int hx=pc(H&x),hy=pc(H&y),nx=pc(x&~H),ny=pc(y&~H);
  for(int a=max(0,p.a-ny);a<=min(nx,p.a);a++){
   for(int u=max(0,p.u-(hy+p.a-a));u<=min(p.u,hx+a);u++){
    g[which]={x,a,u};g.push_back({y,p.a-a,p.u-u});
    bool ok=dfs(g,need);g.pop_back();g[which]=p;
    if(!ok)return false;
   }
  }return true;
 }
};
int main(){
 init();
 for(int h:{17,16,15,14,13,8,12,9,10,11}){
  auto oo=orbits(h);
  for(int b:{35,34,33}){
   if(2*h>b||b-2*h>18)continue;
   // At b=33, h>=14 is already settled by the (14,5,1) template.
   if(b==33&&h>=14)continue;
   Search s;s.b=b;s.h=h;s.mode=(b!=33);s.T=s.mode?96:48;s.d=4*(b-33);
   int secs=h>=14?7:(h==13||h==8?14:(h==12?10:4));
   s.end=Cl::now()+chrono::seconds(secs);
   vector<char> done(oo.size());int count=0;long long wt=0,total=0;
   for(auto p:oo)total+=p.second;
   for(int lim:{1,96,4000,10000000}){
    s.lim=lim;
    for(int i=0;i<(int)oo.size();i++){
     if(Cl::now()>s.end)break;
     if(done[i])continue;
     s.H=oo[i].first;s.local=0;
     vector<Block> g={{ALL,18-h,b-2*h}};
     if(s.dfs(g,65535)){done[i]=1;count++;wt+=oo[i].second;}
    }
    if(count==(int)oo.size()||Cl::now()>s.end)break;
   }
   printf("b=%d h=%d mode=%s certified=%d/%zu labeled_H=%lld/%lld nodes=%lld leaves=%lld fixed_B_bank_misses=%lld\n",
    b,h,s.mode?"untwisted":"all_lifts",count,oo.size(),wt,total,s.nodes,s.leaves,s.unresolved);
   fflush(stdout);
  }
 }
}
'''
with TemporaryDirectory(prefix="egz_final_") as d:
    p=Path(d)/"c.cpp"
    p.write_text(src)
    exe=p.with_suffix("")
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=277)
```
