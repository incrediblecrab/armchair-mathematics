```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def tableaux(r,g,m,plant=False):
    a=[()] * 8
    c=[0]*8
    def rows(i):
        if i==8:
            if tuple(c)==m:
                yield tuple(a)
            return
        def letters(j,rem,lim,rev):
            if rem>lim:
                return
            hi=min(rem,m[j]-c[j],c[j-1]-c[j] if j else rem)
            for q in range(0 if j else rem,hi+1):
                c[j]+=q
                if j:
                    yield from letters(j-1,rem-q,lim-a[i-1][j-1],rev+(q,))
                else:
                    a[i]=(rev+(q,))[::-1]
                    yield from rows(i+1)
                c[j]-=q
        yield from letters(i,r[i],r[i] if not i else g[i-1]+r[i-1],())
    if plant:
        a[:3]=[(r[0],),(1,r[1]-1),(0,2,0)]
        c[0]=c[1]=r[0]+1
    yield from rows(3 if plant else 0)

r=(5,5,1,2,2,2,2,2); g=(2,1,1,0,0,2,1); m=(6,6,5,2,2,0,0,0)
def word(a):
    return "/".join("".join(str(j+1)*v for j,v in enumerate(row)) for row in a)
def twice(a):return tuple(2*x for x in a)
base=list(tableaux(r,g,m))
print("sharp control base:",[word(a) for a in base],flush=True)
doubled=list(tableaux(twice(r),twice(g),twice(m)))
plants=[a for a in doubled if a[1][0]==1 and a[2][1]==2]
print("control H(2), planted count, first plant:",len(doubled),len(plants),word(plants[0]),flush=True)

def positive(a,b,d):
    if sum(a)+sum(b)!=sum(d) or any(x>y for x,y in zip(a,d)):return False
    cells=[(i,j) for i in range(len(d)) for j in range(d[i]-1,a[i]-1,-1)]
    tab={};used=[0]*len(b)
    def f(h):
        if h==len(cells):return True
        i,j=cells[h]
        for x in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[x]==b[x] or (x and used[x]==used[x-1]):continue
            tab[i,j]=x;used[x]+=1
            ok=f(h+1)
            used[x]-=1;del tab[i,j]
            if ok:return True
        return False
    return f(0)

horn=[]
for k in range(1,7):
    shapes=[(sum(1<<j for j in s),tuple(s[j]-j for j in reversed(range(k))))
            for s in combinations(range(7),k)]
    for I,a in shapes:
        for J,b in shapes:
            for K,d in shapes:
                if positive(a,b,d):horn.append((I,J,K))

# Extend the plant exclusion from 2<=t<=6 to unbounded t for the same
# tail box. Hold (mu1-t,mu2-t,mu3,...,mu7) fixed. Increasing t by one
# injects base tableaux by adding a one and a two to the first two rows.
# The Horn system gives the *exact least t* at each tail-gap profile;
# no cutoff on t or sampling. Only new joint minima above 6 need a count.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using A=array<int,8>;using V=array<int,5>;using W=array<int,6>;
const int inf=1000000000;
int pc(int i){return __builtin_popcount(i);}
struct Count{
 A r{},g{},m{},c{},suf{};int a[8][8]{},n=0;
 void row(int i){
   if(i==8){assert(c==m);++n;return;}
   int need=0;
   for(int j=7;j>=0;--j){
     need+=m[j]-c[j];if(need>suf[max(i,j)])return;
   }
   fillrow(i,i,r[i],i?g[i-1]+r[i-1]:r[0]);
 }
 void fillrow(int i,int j,int rem,int lim){
   if(rem>lim)return;
   int hi=min(rem,m[j]-c[j]);if(j)hi=min(hi,c[j-1]-c[j]);
   int lo=j?0:rem;if(i==7)lo=max(lo,m[j]-c[j]);
   for(int x=lo;x<=hi && n<4;++x){
     c[j]+=x;a[i][j]=x;
     if(j)fillrow(i,j-1,rem-x,lim-a[i-1][j-1]);else row(i+1);
     c[j]-=x;
   }
 }
 int run(A R,A G,A M){
   r=R;g=G;m=M;c={};n=0;
   for(int i=7;i>=0;--i)suf[i]=r[i]+(i<7?suf[i+1]:0);
   row(0);return n;
 }
};
struct H{int j,id,b0,i,k;};
struct Search{
 A r{},g{},p{};V lo{},w{},v{};
 vector<H> hs;vector<W> weights;vector<int> rhs,limit;
 vector<pair<W,int>> active;
 int us[128]{},minshift=0,maxmin=6;
 long long contents=0,minima=0,boxes=0,hist[5]{};
 Count count;
 void load(){
   int i,j,k;map<W,int> ids;
   while(cin>>i>>j>>k){
     W a{};
     for(int z=0;z<5;++z){
       int mask=(1<<(2+z))-1;
       a[z]=pc(i&mask)-pc(k&mask);assert(a[z]>=0);
     }
     a[5]=pc(j&3)-pc(k&3);assert(a[5]>=0);
     if(!ids.count(a)){ids[a]=weights.size();weights.push_back(a);}
     hs.push_back({j,ids.at(a),0,i,k});
   }
   rhs.resize(weights.size());limit.resize(weights.size());
 }
 void setup(){
   int l[7]{},nu[7]{},L[128]{},N[128]{};
   for(int z=4;z>=0;--z){
     lo[z]=max(0,r[z+3]-r[z+2]);w[z]=r[z+3]-lo[z];
     l[z+1]=l[z+2]+2*lo[z];
   }
   l[0]=l[1];
   for(int i=0;i<7;++i)nu[i]=l[i]+(i<2?13:2*r[i+1]);
   for(int i=1;i<128;++i){
     int b=__builtin_ctz(i),u=i&(i-1);L[i]=L[u]+l[b];N[i]=N[u]+nu[b];
   }
   for(auto &h:hs)h.b0=N[h.k]-L[h.i]-12*pc(h.j&3);
   for(size_t id=0;id<weights.size();++id){
     limit[id]=0;for(int z=0;z<5;++z)limit[id]+=weights[id][z]*w[z];
   }
 }
 int threshold(const V &d){
   int need=minshift;
   for(auto &[a,b]:active){
     int k=b;for(int z=0;z<5;++z)k-=a[z]*d[z];
     if(k<=0)continue;
     if(!a[5])return inf;
     need=max(need,(k+a[5]-1)/a[5]);
   }
   return need;
 }
 void test(int k){
   for(int z=0;z<5;++z)if(v[z]){
     --v[z];bool smaller=threshold(v)==k;++v[z];if(smaller)return;
   }
   ++minima;int t=6+k;maxmin=max(maxmin,t);
   A m=p;m[0]+=t;m[1]+=t;r[0]=r[1]=t;
   for(int z=0;z<5;++z)g[z+2]=lo[z]+v[z];
   int n=count.run(r,g,m);++hist[n];
   if(n<4){
     cout<<"SMALL base="<<n<<" r=";for(int x:r)cout<<x<<',';
     cout<<" g=";for(int x:g)cout<<x<<',';cout<<" mu=";for(int x:m)cout<<x<<',';
     cout<<endl;exit(0);
   }
 }
 void grid(int z){
   int cur=threshold(v);if(!cur)return;
   V hi=v;for(int j=z;j<5;++j)hi[j]=w[j];
   int best=threshold(hi);if(best==inf)return;
   if(best==cur){test(cur);return;}
   assert(z<5);
   for(v[z]=0;v[z]<=w[z];++v[z])grid(z+1);
   v[z]=0;
 }
 void content(){
   ++contents;
   for(int i=1;i<128;++i)us[i]=us[i&(i-1)]+2*p[__builtin_ctz(i)];
   fill(rhs.begin(),rhs.end(),0);
   minshift=max(0,p[2]-p[1]-6);
   bool grows=minshift>0;
   for(auto h:hs){
     int b=h.b0-us[h.j];if(b<=0)continue;b=(b+1)/2;
     if(!weights[h.id][5] && b>limit[h.id])return;
     if(weights[h.id][5])grows=true;
     rhs[h.id]=max(rhs[h.id],b);
   }
   if(!grows)return;
   active.clear();for(size_t i=0;i<rhs.size();++i)
     if(rhs[i])active.push_back({weights[i],rhs[i]});
   v={};grid(0);
 }
 void part(int j,int rem,int upper){
   if(j==7){if(!rem)content();return;}
   for(int x=(rem+6-j)/(7-j);x<=min(upper,rem);++x){
     p[j]=x;part(j+1,rem-x,x);
   }
 }
 void run(){
   g[0]=g[1]=r[2]=1;auto st=chrono::steady_clock::now();
   for(int tier=1;tier<=4;++tier){
     for(int a=1;a<=tier;++a)for(int b=1;b<=tier;++b)for(int c=1;c<=tier;++c)
     for(int d=1;d<=tier;++d)for(int f=1;f<=tier;++f){
       if(max({a,b,c,d,f})!=tier)continue;
       r[3]=a;r[4]=b;r[5]=c;r[6]=d;r[7]=f;setup();int n=1+a+b+c+d+f;
       for(p[0]=1;p[0]<=n-1;++p[0])for(p[1]=1;p[1]<=min(p[0],n-p[0]);++p[1])
         part(2,n-p[0]-p[1],n);
       ++boxes;
       if(chrono::duration<double>(chrono::steady_clock::now()-st).count()>240){
         cout<<"partial boxes="<<boxes<<" contents="<<contents<<" new minima="<<minima<<endl;return;
       }
     }
     cout<<"tail_max_through="<<tier<<" boxes="<<boxes<<" normalized_contents="<<contents
         <<" new_joint_minima="<<minima<<" largest_new_minimal_t="<<maxmin
         <<" histogram_0,1,2,3,4plus=";for(auto h:hist)cout<<h<<',';cout<<endl;
   }
 }
};
int main(){Search x;x.load();x.run();}
'''
with TemporaryDirectory(prefix="lr_ballot_unbounded_t_") as name:
    root=Path(name)
    (root/"s.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(root/"s.cpp"),"-o",str(root/"s")],check=True)
    subprocess.run([str(root/"s")],input="".join("%d %d %d\n"%h for h in horn),
                   text=True,check=True,timeout=265)
```
