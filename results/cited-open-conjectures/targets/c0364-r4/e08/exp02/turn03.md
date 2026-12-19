```python
from itertools import combinations
from pathlib import Path
import shutil, subprocess, tempfile

def lr_positive(a, b, d):
    if sum(a) + sum(b) != sum(d) or any(x > y for x, y in zip(a, d)):
        return False
    cells = [(i,j) for i in range(len(d)) for j in range(d[i]-1,a[i]-1,-1)]
    tab, used = {}, [0]*len(b)
    def visit(p):
        if p == len(cells):
            return True
        i,j = cells[p]
        for x in range(tab.get((i-1,j),-1)+1, tab.get((i,j+1),len(b)-1)+1):
            if used[x] == b[x] or (x and used[x] == used[x-1]):
                continue
            used[x] += 1
            tab[i,j] = x
            ok = visit(p+1)
            del tab[i,j]
            used[x] -= 1
            if ok:
                return True
        return False
    return visit(0)

horn = []
for k in range(1,7):
    shapes = [(sum(1<<j for j in s), tuple(s[i]-i for i in reversed(range(k))))
              for s in combinations(range(7), k)]
    for I,a in shapes:
        for J,b in shapes:
            for K,d in shapes:
                if lr_positive(a,b,d):
                    horn.append((I,J,K))

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using V=array<int,5>;
using A=array<int,8>;
using T=array<A,8>;
struct Count {
 A r{},g{},m{},c{},suffix{};
 T a{},one{};
 vector<T> saved;
 int cap=0,n=0;
 void rows(int i) {
   if(i==8) {if(c!=m)abort();++n; if(n<=3)saved.push_back(a);one=a;return;}
   int need=0;
   for(int j=7;j>=0;--j) {
     if(c[j]>m[j])return;
     need+=m[j]-c[j];
     if(need>suffix[max(i,j)])return;
   }
   letters(i,i,r[i],i?g[i-1]+r[i-1]:r[0]);
 }
 void letters(int i,int j,int rem,int lim) {
   if(rem>lim)return;
   int hi=min(rem,m[j]-c[j]);
   if(j)hi=min(hi,c[j-1]-c[j]);
   int lo=j?0:rem;
   if(i==7)lo=max(lo,m[j]-c[j]);
   for(int q=lo;q<=hi && n<cap;++q){
     c[j]+=q;a[i][j]=q;
     if(j)letters(i,j-1,rem-q,lim-a[i-1][j-1]);else rows(i+1);
     c[j]-=q;
   }
 }
 int run(A R,A G,A M,bool plant,int bound) {
   int scale=plant?2:1;
   a={};c={};saved.clear();n=0;cap=bound;
   for(int i=7;i>=0;--i){
     r[i]=scale*R[i];g[i]=scale*G[i];m[i]=scale*M[i];
     suffix[i]=r[i]+(i<7?suffix[i+1]:0);
   }
   if(plant){
     a[0][0]=r[0];a[1][0]=1;a[1][1]=r[1]-1;a[2][1]=2;
     c[0]=c[1]=r[0]+1;rows(3);
   } else rows(0);
   return n;
 }
};
struct H {int i,j,k,id;};
struct Run {
 vector<H> hs;
 vector<V> coeff;
 vector<int> rhs,limit;
 vector<pair<int,int>> active;
 A r{},g{},m{};
 V lo{},w{},v{};
 int left[128]{},outer[128]{},u[128]{};
 Count count;
 long long jobs=0,contents=0,eligible=0,minima=0,checked=0,hist[5]{};
 bool shown=false;
 void load(){
   int i,j,k;map<V,int> ids;
   while(cin>>i>>j>>k){
     V a{};
     for(int z=0;z<5;++z){
       int mask=(1<<(z+2))-1;
       a[z]=__builtin_popcount(i&mask)-__builtin_popcount(k&mask);
       if(a[z]<0)abort();
     }
     if(!ids.count(a)){ids[a]=coeff.size();coeff.push_back(a);}
     hs.push_back({i,j,k,ids.at(a)});
   }
   rhs.resize(coeff.size());limit.resize(coeff.size());
 }
 void setup(){
   // The planted prefix ends with totals (2t+1,2t+1), and its last row
   // consists solely of twos. Two forced straight rows of length 2t+1
   // have the same continuation: in row four, entries <=2 must fit in 2g3.
   int l[7]{},nu[7]{};
   for(int z=4;z>=0;--z){
     lo[z]=max(0,r[z+3]-r[z+2]);w[z]=r[z+3]-lo[z];
     l[z+1]=l[z+2]+2*lo[z];
   }
   l[0]=l[1];
   for(int j=0;j<7;++j)nu[j]=l[j]+(j<2?2*r[0]+1:2*r[j+1]);
   for(int mask=1;mask<128;++mask){
     int b=__builtin_ctz(mask),p=mask&(mask-1);
     left[mask]=left[p]+l[b];outer[mask]=outer[p]+nu[b];
   }
   for(int id=0;id<(int)coeff.size();++id){
     limit[id]=0;for(int z=0;z<5;++z)limit[id]+=w[z]*coeff[id][z];
   }
 }
 bool fits(const V &d){
   for(auto [id,b]:active){
     int sum=0;for(int z=0;z<5;++z)sum+=coeff[id][z]*d[z];
     if(sum<b)return false;
   }
   return true;
 }
 static void printA(const A &a){for(int x:a)cout<<x<<',';}
 static void printT(const T &a){
   for(int i=0;i<8;++i){cout<<'/';for(int j=0;j<=i;++j)
     for(int k=0;k<a[i][j];++k)cout<<j+1;}
 }
 void test(){
   for(int z=0;z<5;++z)if(v[z]){
     --v[z];bool ok=fits(v);++v[z];if(ok)return;
   }
   ++minima;
   for(int z=0;z<5;++z)g[z+2]=lo[z]+v[z];
   int n=count.run(r,g,m,false,4);++hist[n];
   if(n<4 || !shown || minima%4093==0){
     auto tabs=count.saved;
     if(count.run(r,g,m,true,1)!=1){cerr<<"Horn/direct mismatch"<<endl;abort();}
     ++checked;
     if(!shown || (n<4 && hist[n]<=3)){
       cout<<"minimum base_count"<<(n==4?">=":"=")<<n<<" r=";printA(r);
       cout<<" gaps=";printA(g);cout<<" mu=";printA(m);
       cout<<" plant=";printT(count.one);cout<<endl;shown=true;
     }
     if(n==3){
       bool col=false;
       for(int p=0;p<3;++p){
         bool mid=true;
         for(int i=0;i<8;++i)for(int j=0;j<=i;++j)
           mid &= 2*tabs[p][i][j]==tabs[(p+1)%3][i][j]+tabs[(p+2)%3][i][j];
         col|=mid;
       }
       if(!col){
         cout<<"CERTIFICATE r=";printA(r);cout<<" gaps=";printA(g);
         cout<<" mu=";printA(m);cout<<" plant=";printT(count.one);
         for(auto &tab:tabs){cout<<" base=";printT(tab);}cout<<endl;exit(0);
       }
     }
   }
 }
 void grid(int z){
   if(fits(v)){test();return;}
   if(z==5)return;
   V hi=v;for(int j=z;j<5;++j)hi[j]=w[j];
   if(!fits(hi))return;
   for(v[z]=0;v[z]<=w[z];++v[z])grid(z+1);
   v[z]=0;
 }
 void content(){
   ++contents;
   for(int mask=1;mask<128;++mask)u[mask]=u[mask&(mask-1)]+2*m[__builtin_ctz(mask)];
   fill(rhs.begin(),rhs.end(),0);
   for(auto h:hs){
     int b=outer[h.k]-left[h.i]-u[h.j];
     if(b<=0)continue;
     int lb=(b+1)/2;
     if(lb>limit[h.id])return;
     rhs[h.id]=max(rhs[h.id],lb);
   }
   active.clear();for(int id=0;id<(int)rhs.size();++id)
     if(rhs[id])active.push_back({id,rhs[id]});
   ++eligible;v.fill(0);grid(0);
 }
 void part(int j,int rem,int bound){
   if(j==7){if(rem==0)content();return;}
   int low=max((rem+6-j)/(7-j),j<2?r[0]+1:0);
   for(int x=low;x<=min(rem,bound);++x){m[j]=x;part(j+1,rem-x,x);}
 }
 void stats(){
   cout<<"jobs="<<jobs<<" candidate_contents="<<contents<<" plantable_contents="<<eligible
       <<" minimal_profiles="<<minima<<" directly_verified_plants="<<checked
       <<" minima_by_base_count_0,1,2,3,4plus=";
   for(auto h:hist)cout<<h<<',';cout<<endl;
 }
};
int main(){
 Run e;e.load();e.g[0]=e.g[1]=1;
 auto start=chrono::steady_clock::now();
 for(int tier=1;tier<=4;++tier){
   for(int t=2;t<=6;++t)for(int a=1;a<=tier;++a)for(int b=1;b<=tier;++b)
   for(int c=1;c<=tier;++c)for(int d=1;d<=tier;++d)for(int f=1;f<=tier;++f){
     if(max({a,b,c,d,f})!=tier)continue;
     e.r={t,t,1,a,b,c,d,f};e.setup();int size=2*t+1+a+b+c+d+f;
     e.part(0,size,size);++e.jobs;
     if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>245){
       cout<<"partial tier="<<tier<<" last_r=";Run::printA(e.r);cout<<endl;e.stats();return 0;
     }
   }
   cout<<"complete tier="<<tier<<' ';e.stats();
 }
}
'''
with tempfile.TemporaryDirectory(prefix="lr_ballot_") as name:
    root = Path(name)
    (root/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(root/"s.cpp"),
                    "-o",str(root/"s")],check=True)
    print("rank_7_Horn_inequalities =",len(horn),flush=True)
    subprocess.run([str(root/"s")],input="".join("%d %d %d\n"%h for h in horn),
                   text=True,check=True,timeout=269)
```
