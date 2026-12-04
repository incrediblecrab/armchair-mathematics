```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Refine the previous >=4 bound: A=(row-two ones=1,row-three letter=2)
# and B=(0,1) have identical prefix content. Replacing A by B only relaxes
# column strictness. Are two distinct A tails already forced by the plant?
# Count at the minimal gap profiles; if not, retain the first exception
# and identify the prefix types supplying its four tableaux.
def positive(a,b,d):
    if sum(a)+sum(b)!=sum(d) or any(x>y for x,y in zip(a,d)):return False
    cells=[(i,j) for i in range(len(d)) for j in range(d[i]-1,a[i]-1,-1)]
    u=[0]*len(b);T={}
    def rec(p):
        if p==len(cells):return True
        i,j=cells[p]
        for x in range(T.get((i-1,j),-1)+1,T.get((i,j+1),len(b)-1)+1):
            if u[x]==b[x] or (x and u[x]==u[x-1]):continue
            u[x]+=1;T[i,j]=x
            y=rec(p+1)
            u[x]-=1;del T[i,j]
            if y:return True
        return False
    return rec(0)

horn=[]
for k in range(1,7):
    shapes=[(sum(1<<j for j in s),tuple(s[j]-j for j in reversed(range(k))))
            for s in combinations(range(7),k)]
    for I,a in shapes:
        for J,b in shapes:
            for K,d in shapes:
                if positive(a,b,d):horn.append((I,J,K))

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using A=array<int,8>;using V=array<int,5>;
struct H{int i,j,k,id,b;};
struct Run{
 vector<H> hs;vector<V> wt;vector<int> rhs,limit;
 vector<pair<V,int>> cuts;
 A r{},g{},m{},c{},suf{};int tab[8][8]{},n,cap;
 V lo{},w{},v{};
 long long jobs=0,mins=0,ac[3]{},bc[5]{};
 bool example=false;
 void load(){
   int i,j,k;map<V,int> ids;
   while(cin>>i>>j>>k){
     V a{};
     for(int z=0;z<5;++z){
       int mask=(1<<(2+z))-1;
       a[z]=__builtin_popcount(i&mask)-__builtin_popcount(k&mask);
       assert(a[z]>=0);
     }
     if(!ids.count(a)){ids[a]=wt.size();wt.push_back(a);}
     hs.push_back({i,j,k,ids[a],0});
   }
   rhs.resize(wt.size());limit.resize(wt.size());
 }
 void setup(){
   int l[7]{},nu[7]{},L[128]{},N[128]{};
   for(int z=4;z>=0;--z){
     lo[z]=max(0,r[z+3]-r[z+2]);w[z]=r[z+3]-lo[z];
     l[z+1]=l[z+2]+2*lo[z];
   }
   l[0]=l[1];
   for(int j=0;j<7;++j)nu[j]=l[j]+(j<2?2*r[0]+1:2*r[j+1]);
   for(int u=1;u<128;++u){
     int j=__builtin_ctz(u),p=u&(u-1);L[u]=L[p]+l[j];N[u]=N[p]+nu[j];
   }
   for(auto &h:hs)h.b=N[h.k]-L[h.i];
   for(int id=0;id<(int)wt.size();++id){
     limit[id]=0;for(int z=0;z<5;++z)limit[id]+=wt[id][z]*w[z];
   }
   for(int i=7;i>=0;--i)suf[i]=r[i]+(i<7?suf[i+1]:0);
 }
 void row(int i){
   if(i==8){assert(c==m);++n;return;}
   int need=0;for(int j=7;j>=0;--j){
     if(c[j]>m[j])return;
     need+=m[j]-c[j];if(need>suf[max(i,j)])return;
   }
   letter(i,i,r[i],g[i-1]+r[i-1]);
 }
 void letter(int i,int j,int rem,int lim){
   if(rem>lim)return;
   int hi=min(rem,m[j]-c[j]);if(j)hi=min(hi,c[j-1]-c[j]);
   int low=j?0:rem;if(i==7)low=max(low,m[j]-c[j]);
   for(int q=low;q<=hi && n<cap;++q){
     c[j]+=q;tab[i][j]=q;
     if(j)letter(i,j-1,rem-q,lim-tab[i-1][j-1]);else row(i+1);
     c[j]-=q;
   }
 }
 int cnt(int x,int y,int bound){
   c={};n=0;cap=bound;
   tab[2][0]=tab[2][1]=tab[2][2]=0;tab[2][y-1]=1;
   c[0]=r[0]+x;c[1]=r[0]-x;
   if(y>1 && c[y-1]>=c[y-2])return 0;
   ++c[y-1];row(3);return n;
 }
 bool fits(const V &d){
   for(auto &[a,b]:cuts){
     int v=0;for(int z=0;z<5;++z)v+=a[z]*d[z];if(v<b)return false;
   }
   return true;
 }
 void test(){
   for(int z=0;z<5;++z)if(v[z]){
     --v[z];bool ok=fits(v);++v[z];if(ok)return;
   }
   ++mins;
   for(int z=0;z<5;++z)g[z+2]=lo[z]+v[z];
   int a=cnt(1,2,2);++ac[a];assert(a>0);
   if(a==1){
     int b=cnt(0,1,4);assert(b>=a);++bc[b];
     if(!example){
       example=true;cout<<"one-A example r=";for(int x:r)cout<<x<<',';
       cout<<" g=";for(int x:g)cout<<x<<',';cout<<" mu=";for(int x:m)cout<<x<<',';
       cout<<" exact (x,y):count ";
       for(int x=0;x<=1;++x)for(int y=1;y<=3;++y)
         cout<<'('<<x<<','<<y<<"):"<<cnt(x,y,1000000000)<<' ';
       cout<<endl;
     }
   }
 }
 void grid(int z){
   if(fits(v)){test();return;}
   if(z==5)return;
   V hi=v;for(int j=z;j<5;++j)hi[j]=w[j];if(!fits(hi))return;
   for(v[z]=0;v[z]<=w[z];++v[z])grid(z+1);
   v[z]=0;
 }
 void content(){
   int u[128]{};
   for(int mask=1;mask<128;++mask)u[mask]=u[mask&(mask-1)]+2*m[__builtin_ctz(mask)];
   fill(rhs.begin(),rhs.end(),0);
   for(auto h:hs){
     int b=h.b-u[h.j];if(b<=0)continue;
     int q=(b+1)/2;if(q>limit[h.id])return;rhs[h.id]=max(rhs[h.id],q);
   }
   cuts.clear();for(int i=0;i<(int)rhs.size();++i)if(rhs[i])cuts.push_back({wt[i],rhs[i]});
   v={};grid(0);
 }
 void part(int j,int rem,int upper){
   if(j==7){if(!rem)content();return;}
   for(int x=max((rem+6-j)/(7-j),j<2?r[0]+1:0);x<=min(rem,upper);++x){
     m[j]=x;part(j+1,rem-x,x);
   }
 }
 void stats(){
   cout<<" jobs="<<jobs<<" minimal_profiles="<<mins<<" A=0,1,2plus:";
   for(auto x:ac)cout<<x<<',';cout<<" B=0,1,2,3,4plus_among_A=1:";
   for(auto x:bc)cout<<x<<',';cout<<endl;
 }
 void run(){
   g[0]=g[1]=1;auto st=chrono::steady_clock::now();
   for(int tier=1;tier<=4;++tier){
     for(int t=2;t<=6;++t)for(int a=1;a<=tier;++a)for(int b=1;b<=tier;++b)
     for(int c=1;c<=tier;++c)for(int d=1;d<=tier;++d)for(int f=1;f<=tier;++f){
       if(max({a,b,c,d,f})!=tier)continue;
       r={t,t,1,a,b,c,d,f};setup();int size=2*t+1+a+b+c+d+f;
       part(0,size,size);++jobs;
       if(chrono::duration<double>(chrono::steady_clock::now()-st).count()>240){
         cout<<"partial tier="<<tier;stats();return;
       }
     }
     cout<<"complete tier="<<tier;stats();
   }
 }
};
int main(){Run x;x.load();x.run();}
'''
with TemporaryDirectory(prefix="lr_tail_pairs_") as name:
    p=Path(name)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],input="".join("%d %d %d\n"%h for h in horn),
                   text=True,check=True,timeout=265)
```
