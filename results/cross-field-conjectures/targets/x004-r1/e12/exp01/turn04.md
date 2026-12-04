```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import tempfile, subprocess, pathlib

I=tuple(range(12))
def sw(p,k): return p[:k]+(p[k+1],p[k])+p[k+2:]
@lru_cache(None)
def connected(n):
    out=[]
    for d in range(1,n//2+1):
        for w in product(range(d),repeat=n):
            if any(w.count(k)<2 for k in range(d)): continue
            path=[I]
            for k in w: path.append(sw(path[-1],k))
            if path[-1]==I: out.append((w,path))
    return out
def schedules(n):
    S=set()
    for ix in combinations(range(10),n):
        s=tuple(int(t not in ix) for t in range(10))
        S.add(min(s[k:]+s[:k] for k in range(10)))
    return sorted(S)
def fits(s,i,path):
    ix=[s[:t].count(i) for t in range(11)]
    for t in range(10):
        for u in range(t+2,11):
            if ix[u]-ix[t]!=u-t: continue
            a,b=path[ix[t]],path[ix[u]]
            d=[k for k in range(12) if a[k]!=b[k]]
            if not d or (len(d)==2 and d[1]==d[0]+1): return False
    return True
def digits(v): return ''.join(map(str,v))
jobs=[]
for n in (2,4):
    for s in schedules(n):
        pos=[[s[:t].count(i) for t in range(10)] for i in (0,1)]
        aa=[(w,p) for w,p in connected(n) if fits(s,0,p)]
        bb=[(w,p) for w,p in connected(10-n) if fits(s,1,p)]
        for a,p in aa:
            for b,q in bb:
                if len({(p[x],q[y]) for x,y in zip(*pos)})==10:
                    jobs.append(' '.join(map(digits,(s,a,b))))
print("Connected-support simple shape counts by schedule:",Counter(j.split()[0] for j in jobs),flush=True)

# Exact presolve with every item moved by either word marked. Unmarked items
# never cross any item in either report. For a given mover and unordered pair
# their membership in the pre-divergence residual is therefore invariant.
# Equal marked residuals and equal marked orders on them, after aligning
# directions, imply opposite *full twelve-item* gains, not just opposite
# gains in the game with the unmarked items removed.
cpp=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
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
struct Record{int i,x,y,mask; P r,o;};
bool same(const P&a,const P&b,int mask,int n){
 int j=0;
 for(int k=0;k<n;k++)if(mask>>a[k]&1){
  while(!(mask>>b[j]&1))j++;
  if(a[k]!=b[j++])return false;
 }return true;
}
int test(const string&s,const int*at,const Layout&z){
 P p[2]={z.p,z.q};Record old[10];
 for(int t=0;t<10;t++){
  int i=s[t]-'0', k=at[t]+(i?z.hi:z.lo);
  P &r=p[i],&o=p[1-i];
  int x=r[k],y=r[k+1],mask=0;
  for(int j=k;j<z.n;j++)mask|=1<<r[j];
  for(int j=0;o[j]!=x&&o[j]!=y;j++)mask&=~(1<<o[j]);
  for(int h=0;h<t;h++){
   auto &e=old[h];
   if(e.i!=i || !((e.x==x&&e.y==y)||(e.x==y&&e.y==x)))continue;
   if(popcount((unsigned)(mask^e.mask))&1)return 1;
   if(mask==e.mask && e.x==y && same(e.o,o,mask,z.n)){
    swap(r[k],r[k+1]); bool eq=same(e.r,r,mask,z.n);swap(r[k],r[k+1]);
    if(eq)return 2;
   }
  }
  old[t]={i,x,y,mask,r,o};swap(r[k],r[k+1]);
 }
 return 0;
}
int main(){
 string s,a,b;map<string,array<long long,5>> totals;int examples=0;
 while(cin>>s>>a>>b){
  int w[2]={0,0},at[10];for(int t=0;t<10;t++){int i=s[t]-'0';at[t]=(i?b:a)[w[i]++]-'0';}
  auto &ls=layouts(*max_element(a.begin(),a.end())-'0'+2,*max_element(b.begin(),b.end())-'0'+2);
  auto &c=totals[s];c[3]++;bool live=false;
  for(auto &z:ls){
   int v=test(s,at,z);c[v]++;if(v)continue;
   live=true;
   if(examples++<5){
    cout<<"SURVIVOR "<<s<<" "<<a<<" "<<b<<" p=";
    for(int j=0;j<z.n;j++)cout<<int(z.p[j])<<",";
    cout<<" q=";for(int j=0;j<z.n;j++)cout<<int(z.q[j])<<",";
    cout<<" offsets="<<z.lo<<","<<z.hi<<"\n";
   }
  }
  c[4]+=live;
 }
 for(auto &[key,c]:totals){
  cout<<key<<" live-layouts/parity/opposite/shapes/live-shapes";
  for(auto x:c)cout<<" "<<x;cout<<"\n";
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    f=pathlib.Path(d)/"presolve.cpp"; f.write_text(cpp)
    exe=str(f.with_suffix(""))
    subprocess.run(["g++","-std=c++20","-O3",str(f),"-o",exe],check=True)
    subprocess.run([exe],input='\n'.join(jobs),text=True,check=True)
```
