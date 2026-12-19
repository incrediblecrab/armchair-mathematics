```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run
from math import comb, factorial
from functools import cache
from itertools import product
from collections import Counter

work = Path(mkdtemp(prefix="three-port-", dir=".")).resolve()
print("work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using G=array<uint16_t,16>;
using A=array<int,16>;
int n;
int pc(unsigned x){return __builtin_popcount(x);}
int idx(unsigned x){return __builtin_ctz(x);}
void toggle(G& g,int a,int b){g[a]^=1u<<b; g[b]^=1u<<a;}
struct Canon {
 const G& g; G best; int aut=0;
 array<array<int,3>,16> nb;
 template<class T> int compress(const array<T,16>& key,A& c) {
   A p{}; for(int i=0;i<n;i++)p[i]=i;
   sort(p.begin(),p.begin()+n,[&](int i,int j){return key[i]<key[j];});
   int k=0;
   for(int i=0;i<n;i++){if(i && key[p[i]]!=key[p[i-1]])k++;c[p[i]]=k;}
   return k+1;
 }
 void rec(A c,int k) {
   while(k<n) {
     A key{};
     for(int i=0;i<n;i++){
       int a=c[nb[i][0]],b=c[nb[i][1]],d=c[nb[i][2]];
       if(a>b)swap(a,b);if(b>d)swap(b,d);if(a>b)swap(a,b);
       key[i]=(c[i]<<12)|(a<<8)|(b<<4)|d;
     }
     int z=compress(key,c);if(z==k)break;k=z;
   }
   if(k==n){
     G image{};
     for(int i=0;i<n;i++)for(int j:nb[i])image[c[i]]|=1u<<c[j];
     if(!aut||image<best){best=image;aut=1;}else if(image==best)aut++;
     return;
   }
   A count{};for(int i=0;i<n;i++)count[c[i]]++;
   int pick=-1;
   for(int j=0;j<k;j++)if(count[j]>1&&(pick<0||count[j]<count[pick]))pick=j;
   for(int i=0;i<n;i++)if(c[i]==pick){c[i]=k;rec(c,k+1);c[i]=pick;}
 }
 Canon(const G& h):g(h) {
   array<uint64_t,16> key{};
   for(int i=0;i<n;i++){
     unsigned x=g[i];for(int j=0;j<3;j++,x&=x-1)nb[i][j]=idx(x);
     unsigned seen=1u<<i,layer=seen;
     while(layer){
       unsigned next=0;int lateral=0;
       for(x=layer;x;x&=x-1){auto a=g[idx(x)];next|=a;lateral+=pc(a&layer);}
       key[i]=key[i]*1009+pc(layer)*49+lateral;
       layer=next&~seen;seen|=layer;
     }
   }
   A c{};int k=compress(key,c);rec(c,k);
 }
};
int main(int argc,char**argv){
 ofstream out(argv[1]);
 map<G,int> last;
 for(n=4;n<=16;n+=2){
   map<G,int> cur;
   if(n==4){G g{};for(int i=0;i<4;i++)g[i]=15^(1<<i);cur[g]=24;}
   for(auto const& entry:last){
     const G& h=entry.first;
     vector<pair<int,int>> e;
     for(int i=0;i<n-2;i++)for(int j=i+1;j<n-2;j++)if(h[i]&(1<<j))e.emplace_back(i,j);
     for(int i=0;i<(int)e.size();i++)for(int j=0;j<i;j++){
       auto [a,b]=e[i];auto [c,d]=e[j];G s=h;
       toggle(s,a,b);toggle(s,c,d);toggle(s,n-2,n-1);
       int q[3][4]={{a,b,c,d},{a,c,b,d},{a,d,b,c}};
       for(auto& t:q){
         if(t[0]==t[1]||t[2]==t[3])continue;
         G g=s;
         for(int k=0;k<4;k++)toggle(g,t[k],n-2+k/2);
         Canon z(g);cur.emplace(z.best,z.aut);
       }
     }
   }
   for(auto const& [g,a]:cur){out<<n<<' '<<a;for(int i=0;i<n;i++)out<<' '<<g[i];out<<'\n';}
   out.flush();cerr<<"generated n="<<n<<" classes="<<cur.size()<<endl;
   last.swap(cur);
 }
}
'''
(work/"bases.cpp").write_text(src)
run(["g++", "-std=c++17", "-O3", str(work/"bases.cpp"), "-o", str(work/"bases")], check=True)
run([str(work/"bases"), str(work/"bases.txt")], check=True)

# Independent labelled mass: discharge a fixed vertex of positive degree,
# counting the choices of its labelled neighbours by residual degree.
@cache
def completions(hist):
    if not sum(hist):
        return 1
    d = max(i+1 for i, x in enumerate(hist) if x)
    left = list(hist)
    left[d-1] -= 1
    ans = 0
    for a in product(*(range(min(d,x)+1) for x in left)):
        if sum(a) != d:
            continue
        new = [left[j]-a[j]+(a[j+1] if j<2 else 0) for j in range(3)]
        ways = comb(left[0],a[0])*comb(left[1],a[1])*comb(left[2],a[2])
        ans += ways*completions(tuple(new))
    return ans

mass = Counter()
for line in (work/"bases.txt").read_text().splitlines():
    n, aut, *rows = map(int, line.split())
    assert len(rows)==n and all(r.bit_count()==3 for r in rows)
    mass[n] += factorial(n)//aut
all_n = [completions((0,0,n)) for n in range(17)]
connected = [0]*17
for n in range(1,17):
    connected[n] = all_n[n]-sum(comb(n-1,k-1)*connected[k]*all_n[n-k] for k in range(1,n))
    if n>=4 and n%2==0:
        print(n, "generated labelled mass", mass[n], "exact connected mass", connected[n],
              "missing", connected[n]-mass[n])
```

