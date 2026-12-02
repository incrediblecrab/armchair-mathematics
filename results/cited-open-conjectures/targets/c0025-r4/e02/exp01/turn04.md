```python
from itertools import product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

axis = [tuple(2*s*(i==j) for j in range(4)) for i in range(4) for s in (1,-1)]
short = axis + list(product((1,-1),repeat=4))
long = [tuple(2*(s*(k==i)+t*(k==j)) for k in range(4))
        for i,j in combinations(range(4),2) for s,t in product((1,-1),repeat=2)]
roots = short + long
idx = {a:i for i,a in enumerate(short)}
A,B = 1<<24,1<<25
I = [1<<i for i in range(26)]
def root_matrix(a):
    cols = I[:]
    for i,b in enumerate(short):
        if all(x==-y for x,y in zip(a,b)):
            cols[i] ^= (A if a in axis else B ^ (A if a.count(-1)%2 else 0)) ^ (1<<idx[a])
        else:
            c = tuple(x+y for x,y in zip(a,b))
            if c in idx:
                cols[i] ^= 1<<idx[c]
    if a in idx:
        if a[0]%2:
            cols[24] ^= 1<<idx[a]
        if (sum(a)//2)%2:
            cols[25] ^= 1<<idx[a]
    return cols

mats = [root_matrix(a) for a in roots]
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
S = np.array(simple).T
dual = []
pos = []
for k,a in enumerate(roots):
    coeff = np.rint(np.linalg.solve(S,a)).astype(int)
    assert np.array_equal(S@coeff,a)
    if min(coeff)>=0:
        pos.append(k)
    if k>=24:
        assert all(i%2==0 for i in coeff[2:])
        coeff[2:] //= 2
    else:
        coeff[:2] *= 2
    dual.append(roots.index(tuple(S@coeff[::-1])))
assert all(dual[dual[i]]==i for i in range(48))
br = [[0]*26 for _ in I]
for i,a in enumerate(short):
    for j,b in enumerate(short):
        c = tuple(x+y for x,y in zip(a,b))
        if not any(c):
            br[i][j] = A if a in axis else B ^ (A if a.count(-1)%2 else 0)
        elif c in idx:
            br[i][j] = 1<<idx[c]
    if a[0]%2: br[i][24]=br[24][i]=1<<i
    if sum(a)//2%2: br[i][25]=br[25][i]=1<<i
inp = [v for m in mats for v in m] + dual + pos + [v for row in br for v in row]

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t;
using M=array<U,26>;
using Key=vector<U>;
const int N=69888;
M I,R[48]; int dual[48],pos[24];
U bt[26][4][256],sqbyte[4][256];
int lo(U a){return __builtin_ctz(a);}
U ev(const M &m,U x){U z=0;while(x){z^=m[lo(x)];x&=x-1;}return z;}
M mul(const M &a,const M &b){M c;for(int i=0;i<26;i++)c[i]=ev(a,b[i]);return c;}
struct Tab{
 U t[4][256]{};
 void set(const M &m){for(int k=0;k<4;k++)for(int x=1;x<256;x++)
  t[k][x]=t[k][x&(x-1)]^((8*k+lo(x)<26)?m[8*k+lo(x)]:0);}
 U op(U x)const{return t[0][x&255]^t[1][x>>8&255]^t[2][x>>16&255]^t[3][x>>24];}
};
U br(U x,U y){U z=0;while(x){auto &t=bt[lo(x)];x&=x-1;
 z^=t[0][y&255]^t[1][y>>8&255]^t[2][y>>16&255]^t[3][y>>24];}return z;}
U sq(U x){U z=0,p=0;for(int k=0;k<4;k++){
 U b=(x>>(8*k))&255, y=b<<(8*k);z^=sqbyte[k][b]^br(p,y);p^=y;}return z;}
U bm(U x){U z=0;while(x){int i=lo(x);x&=x-1;int j=i<8?(i^1):i<24?(8+((i-8)^15)):(i^1);z|=1u<<j;}return z;}
vector<U> om,omdual; unordered_map<U,int> ix;
struct Basis{
 M p{},tr{};vector<U> b;
 bool add(U x,U &rel){U y=x;rel=0;while(y){int j=lo(y);if(!p[j]){
    p[j]=y;tr[j]=rel^(1u<<b.size());b.push_back(x);return true;}
    rel^=tr[j];y^=p[j];}return false;}
};
U charpoly(const M &m){
 Basis b;U cp=1;
 for(U x:I){U rel;int old=b.b.size();if(!b.add(x,rel))continue;
    do{x=ev(m,x);}while(b.add(x,rel));
    U factor=(1u<<(b.b.size()-old))^(rel>>old), t=0;
    while(factor){t^=cp<<lo(factor);factor&=factor-1;}cp=t;}
 return cp;
}
int rk1(const M &m){U p[26]{};int n=0;for(int k=0;k<26;k++){U y=m[k]^I[k];
 while(y){int j=lo(y);if(!p[j]){p[j]=y;n++;break;}y^=p[j];}}return n;}
Key coarse(const M &x,const M &y){
 Key key;
 for(const M *a:{&x,&y}){key.push_back(charpoly(*a));M p=*a;
  for(int j=0;j<4;j++){key.push_back(rk1(p));p=mul(p,p);}
  p=mul(mul(*a,*a),*a);key.push_back(rk1(p));key.push_back(rk1(mul(p,p)));}
 return key;
}
struct Op{int a,b;U rel;bool fresh;};
vector<Op> recipe(const Tab &g,U x){
 Basis b;U rel;b.add(x,rel);vector<Op> ops;
 auto add=[&](int i,int j,U z){U r;bool f=b.add(z,r);ops.push_back({i,j,r,f});};
 for(int i=0;i<(int)b.b.size();i++){U u=b.b[i];
   add(i,-1,g.op(u));add(i,-2,sq(u));
   for(int j=0;j<i;j++)add(i,j,br(u,b.b[j]));}
 if(b.b.size()!=26)ops.clear();return ops;
}
bool possible(const Tab &g,U w,const vector<Op> &ops){
 M b{};b[0]=w;int n=1;
 for(auto &o:ops){U x=b[o.a],z=o.b==-1?g.op(x):o.b==-2?sq(x):br(x,b[o.b]);
  if(o.fresh)b[n++]=z;else if(ev(b,o.rel)!=z)return false;}
 return true;
}
struct Colors{int order=1,fix=0;map<uint64_t,vector<int>> bins;};
Colors color(const M &m){
 Tab g;g.set(m);vector<int> perm(N);for(int i=0;i<N;i++)perm[i]=ix.at(g.op(om[i]));
 vector<char> seen(N);Colors c;
 for(int i=0;i<N;i++)if(!seen[i]){
   vector<int> cy;for(int j=i;!seen[j];j=perm[j]){seen[j]=1;cy.push_back(j);}
   int l=cy.size();assert(l<=48);c.order=lcm(c.order,l);c.fix+=l==1;
   uint64_t k=l;
   for(int j=1;j<=l/2;j++)k=(k<<1)|__builtin_parity(omdual[i]&om[cy[j]]);
   k=(k<<6)|l;auto &v=c.bins[k];v.insert(v.end(),cy.begin(),cy.end());}
 return c;
}
uint64_t upper(const M &m,const Colors &c){
 Tab g;g.set(m);vector<pair<int,uint64_t>> bins;for(auto &p:c.bins)bins.push_back({p.second.size(),p.first});
 sort(bins.begin(),bins.end());mt19937 rr(45);
 for(auto [n,k]:bins){auto &v=c.bins.at(k);
  for(int j=0;j<min(18,n);j++){auto ops=recipe(g,om[v[rr()%n]]);if(ops.empty())continue;
   uint64_t b=0;for(int i:v)b+=possible(g,om[i],ops);assert(b>=1);return b;}}
 return 0;
}
using Sig=vector<uint64_t>;
void pack(Sig &s,const Colors &c){s.push_back(c.bins.size());for(auto &p:c.bins){s.push_back(p.first);s.push_back(p.second.size());}}
int main(){
 for(int i=0;i<26;i++)I[i]=1u<<i;
 for(auto &m:R)for(auto &x:m)cin>>x;for(auto &x:dual)cin>>x;for(auto &x:pos)cin>>x;
 for(int i=0;i<26;i++){M b;for(auto &x:b)cin>>x;Tab t;t.set(b);
   for(int k=0;k<4;k++)copy(t.t[k],t.t[k]+256,bt[i][k]);}
 for(int k=0;k<4;k++)for(U s=1;s<256;s++){U t=1u<<(8*k+lo(s));U r=(s&(s-1))<<(8*k);
   sqbyte[k][s]=sqbyte[k][s&(s-1)]^br(t,r)^(t&((1u<<24)|(1u<<25)));}
 for(auto &m:R)for(int i=0;i<26;i++){
  assert(sq(m[i])==ev(m,sq(I[i])));
  for(int j=0;j<i;j++)assert(br(m[i],m[j])==ev(m,br(I[i],I[j])));}
 Tab rt[48];for(int i=0;i<48;i++)rt[i].set(R[i]);
 ix.reserve(N*2);om={1u<<24};ix[om[0]]=0;
 for(unsigned i=0;i<om.size();i++)for(int j=0;j<48;j++){
   U w=rt[j].op(om[i]);if(ix.emplace(w,om.size()).second)om.push_back(w);}
 assert(om.size()==N);for(U v:om)omdual.push_back(bm(v));
 const long long G=3311126603366400LL,D=1575353238220800LL;
 string abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuv";
 mt19937 rng(130021);map<Key,int> pre;set<Sig> sig;long long mass=0;int unknown=0;
 auto start=chrono::steady_clock::now();
 for(int it=0;it<45000;it++){
  if(it%100==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
  M m=I,d=I;string word;
  auto append=[&](int i){word.push_back(abc[i]);for(int j=0;j<26;j++){
   m[j]=rt[i].op(m[j]);d[j]=rt[dual[i]].op(d[j]);}};
  if(it%3==0){for(int i:pos)if(rng()&1)append(i);}
  else{int k=36+rng()%80;for(int j=0;j<k;j++)append(rng()%48);}
  auto key=coarse(m,d);
  if(pre[key]++>=9)continue;
  auto c=color(m);if(c.fix)continue;auto e=color(d);
  Sig s(key.begin(),key.end());pack(s,c);pack(s,e);
  if(!sig.insert(s).second)continue;
  auto b=upper(m,c);if(!b)b=upper(d,e);
  // A full Lie-generating orbit forces a centralizing element to be
  // determined by the image of its seed. Successful image tests give
  // an UPPER bound on |C_G|, not an assumed centralizer order.
  if(b)mass+=(G+b-1)/b;else unknown++;
  cout<<"class "<<sig.size()<<" order "<<c.order<<" C_upper "<<b
      <<" fixes "<<c.fix<<","<<e.fix<<" word "<<word<<endl;
  assert(mass<=D);
  if(mass==D)break;
 }
 cout<<"distinct omitted profiles "<<sig.size()<<" unknown "<<unknown
     <<" certified mass lower bound "<<mass<<" unaccounted "<<D-mass<<endl;
}
'''
with TemporaryDirectory() as td:
    source,exe = Path(td)/"classcheck.cpp",Path(td)/"classcheck"
    source.write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(source),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=" ".join(map(str,inp)),text=True,check=True,timeout=269)
```
