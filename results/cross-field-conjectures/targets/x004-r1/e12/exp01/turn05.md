```python
from itertools import product, combinations
from functools import lru_cache
import pathlib, subprocess, tempfile

I=tuple(range(12))
def sw(p,k): return p[:k]+(p[k+1],p[k])+p[k+2:]
@lru_cache(None)
def words(n):
    ans=[]
    for d in range(1,n//2+1):
        for w in product(range(d),repeat=n):
            if any(w.count(k)<2 for k in range(d)): continue
            path=[I]
            for k in w: path.append(sw(path[-1],k))
            if path[-1]==I: ans.append((w,path))
    return ans
def fits(s,i,p):
    ix=[s[:t].count(i) for t in range(11)]
    for t in range(10):
        for u in range(t+2,11):
            if ix[u]-ix[t]!=u-t: continue
            d=[k for k in I if p[ix[t]][k]!=p[ix[u]][k]]
            if not d or (len(d)==2 and d[1]==d[0]+1): return False
    return True
def digits(v): return ''.join(map(str,v))
jobs=[]
for n in (2,4):
    ss=set()
    for ix in combinations(range(10),n):
        s=tuple(int(t not in ix) for t in range(10))
        ss.add(min(s[k:]+s[:k] for k in range(10)))
    for s in sorted(ss):
        pos=[[s[:t].count(i) for t in range(10)] for i in (0,1)]
        for a,p in words(n):
            if not fits(s,0,p): continue
            for b,q in words(10-n):
                if fits(s,1,q) and len({(p[x],q[y]) for x,y in zip(*pos)})==10:
                    jobs.append(' '.join(map(digits,(s,a,b))))

cpp=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using P=array<int8_t,12>;
struct Layout {P p,q;int n,lo,hi;};
map<pair<int,int>,vector<Layout>> cache;
vector<Layout>& layouts(int a,int b){
 auto key=make_pair(a,b);
 if(cache.count(key))return cache[key];
 auto &out=cache[key]; vector<int> qb;
 auto rec=[&](auto&&self,int used,int fresh)->void{
  if((int)qb.size()<b){
   for(int j=0;j<a;j++)if(!(used>>j&1)){qb.push_back(j);self(self,used|(1<<j),fresh);qb.pop_back();}
   qb.push_back(a+fresh);self(self,used,fresh+1);qb.pop_back();return;
  }
  vector<int> ax(fresh),bx;
  iota(ax.begin(),ax.end(),a);
  for(int j=0;j<a;j++)if(!(used>>j&1))bx.push_back(j);
  do{do{
   for(int l=0;l<=fresh;l++)for(int h=0;h<=(int)bx.size();h++){
    Layout z{};z.n=a+fresh;z.lo=l;z.hi=h;
    int k=0;
    for(int j=0;j<l;j++)z.p[k++]=ax[j];
    for(int j=0;j<a;j++)z.p[k++]=j;
    for(int j=l;j<fresh;j++)z.p[k++]=ax[j];
    k=0;
    for(int j=0;j<h;j++)z.q[k++]=bx[j];
    for(int j:qb)z.q[k++]=j;
    for(int j=h;j<(int)bx.size();j++)z.q[k++]=bx[j];
    out.push_back(z);
   }
  }while(next_permutation(bx.begin(),bx.end()));}while(next_permutation(ax.begin(),ax.end()));
 };
 rec(rec,0,0);return out;
}
struct E {int i,k,l,x,y,mask,lev;P r,o;};
bool same(const P&a,const P&b,int mask,int n){
 int j=0;
 for(int k=0;k<n;k++)if(mask>>a[k]&1){
  while(!(mask>>b[j]&1))j++;
  if(a[k]!=b[j++])return false;
 }return true;
}
using C=array<long long,7>;
void test(const string&s,const int*at,int a,int b,const Layout&z,C&c){
 P p[2]={z.p,z.q}; E e[10];c[0]++;
 for(int t=0;t<10;t++){
  int i=s[t]-'0', k=at[t]+(i?z.hi:z.lo);
  P &r=p[i],&o=p[1-i];
  int x=r[k],y=r[k+1],mask=0,l=0;
  for(int j=k;j<z.n;j++)mask|=1<<r[j];
  while(o[l]!=x&&o[l]!=y)mask&=~(1<<o[l++]);
  for(int h=0;h<t;h++){
   auto &v=e[h];
   if(v.i!=i || !((v.x==x&&v.y==y)||(v.x==y&&v.y==x)))continue;
   if(popcount((unsigned)(mask^v.mask))&1)return;
   if(mask==v.mask && v.x==y && same(v.o,o,mask,z.n)){
    swap(r[k],r[k+1]); bool eq=same(v.r,r,mask,z.n);swap(r[k],r[k+1]);
    if(eq)return;
   }
  }
  e[t]={i,k,l,x,y,mask,z.n-popcount((unsigned)mask),r,o};
  swap(r[k],r[k+1]);
 }
 c[1]++;
 // On both sides of edge t, exactly lev[t] MARKED picks precede
 // the first changed pick. All earlier picks (spectators included)
 // are identical. Follow overlapping unchanged prefixes around the loop.
 for(int t=0;t<10;t++){
  int low=99;
  for(int d=1;d<10;d++){
   int u=(t+d)%10;
   auto &v=e[t],&w=e[u];
   if(low>min(v.lev,w.lev)){
    if(v.lev==w.lev){
     if(v.mask!=w.mask || v.y!=w.x || v.i!=w.i)return;
    }else if(v.lev<w.lev){
     if((w.mask&~v.mask) || (w.mask>>v.y&1))return;
    }else{
     if((v.mask&~w.mask) || (v.mask>>w.x&1))return;
    }
   }
   low=min(low,w.lev);
  }
 }
 c[2]++;
 // One unmarked item may occupy any allowed pair of gaps. Its
 // contribution to the ten residual parities is a single 10-bit vector.
 // At most 12-n nonzero vectors may be used; (0,0) supplies zero padding.
 int target=0;
 for(int t=0;t<10;t++)target|=((12-popcount((unsigned)e[t].mask)-e[t].i)&1)<<t;
 vector<int> g;bitset<1024> seen;
 for(int A=0;A<=z.n;A++)if(!(z.lo<A && A<z.lo+a))
 for(int B=0;B<=z.n;B++)if(!(z.hi<B && B<z.hi+b)){
  int code=0;
  for(int t=0;t<10;t++){
   auto &v=e[t];int gm=v.i?B:A,go=v.i?A:B;
   code|=int(gm>v.k && go>v.l)<<t;
  }
  if(!seen[code]){g.push_back(code);seen.set(code);}
 }
 bitset<1024> got;got.set(0);vector<int> layer{0};
 for(int h=0;h<12-z.n&&!layer.empty();h++){
  vector<int> nx;
  for(int x:layer)for(int y:g)if(!got[x^y]){got.set(x^y);nx.push_back(x^y);}
  layer.swap(nx);
 }
 c[3]+=got[target];c[4]+=got[1023^target];
 if((got[target]||got[1023^target]) && c[5]++<1){
  cout<<"parity survivor "<<s<<" mapped-cuts";
  for(int t=0;t<10;t++)cout<<" "<<e[t].k;
  cout<<" marked ranks ";
  for(int j=0;j<z.n;j++)cout<<int(z.p[j]);cout<<",";
  for(int j=0;j<z.n;j++)cout<<int(z.q[j]);
  cout<<" assignments "<<got[target]<<got[1023^target]<<"\n";
 }
}
int main(){
 string s,w,v;map<string,C> stats;
 while(cin>>s>>w>>v){
  int ix[2]={0,0},at[10];for(int t=0;t<10;t++){int i=s[t]-'0';at[t]=(i?v:w)[ix[i]++]-'0';}
  int a=*max_element(w.begin(),w.end())-'0'+2,b=*max_element(v.begin(),v.end())-'0'+2;
  for(auto &z:layouts(a,b))test(s,at,a,b,z,stats[s]);
 }
 C tot[2]={};
 for(auto &[key,c]:stats){
  int split=count(key.begin(),key.end(),'0')==4;
  cout<<key;
  for(int j=0;j<5;j++){cout<<" "<<c[j];tot[split][j]+=c[j];}cout<<"\n";
 }
 for(int i=0;i<2;i++){
  cout<<"SPLIT "<<(i?4:2)<<" layouts, previous-pass, transcript-pass, parity-pass(first/second):";
  for(int j=0;j<5;j++)cout<<" "<<tot[i][j];cout<<"\n";
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    f=pathlib.Path(d)/"prefix.cpp"; f.write_text(cpp)
    exe=str(f.with_suffix(""))
    subprocess.run(["g++","-std=c++20","-O3",str(f),"-o",exe],check=True)
    subprocess.run([exe],input='\n'.join(jobs),text=True,check=True)
```
