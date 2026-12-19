```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

remaining = list(map(int, """75 79 95 111 119 126 127 238 239 247 254 255 269 329 331 333 335 346 351 364 365 366 367 379 380 382 383 397 457 463 492 493 494 495 503 508 510 511 539 543 591 602 603 607 622 623 635 638 639 795 813 827 831 841 843 845 847 858 859 863 875 876 877 878 879 891 892 894 895 937 941 959 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023""".split()))
E = tuple(combinations(range(5), 2))
def reverse(m):
    F = {(i,5) for i in range(5)} | {e for h,e in enumerate(E) if m>>h&1}
    F = {(5-j,5-i) for i,j in F}
    return sum(1<<h for h,e in enumerate(E) if e in F) if all((i,5) in F for i in range(5)) else m
reps = sorted({min(m,reverse(m)) for m in remaining})
assert len(reps)==74

src=r'''
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using B=uint64_t;using V=vector<int>;using C=array<int,5>;using S=bitset<4096>;
int ix(int x){return __builtin_ctz((unsigned)x);}
int wt(int x){return __builtin_popcount((unsigned)x);}
V seed(int m){
 V g(12);auto edge=[&](int a,int b){g[a]|=1<<b;g[b]|=1<<a;};
 for(int i=0;i<6;i++)edge(i,i+1);
 for(int i=0;i<5;i++){edge(i,7+i);edge(6,7+i);}
 int h=0;for(int i=7;i<12;i++)for(int j=i+1;j<12;j++)if(m&(1<<h++))edge(i,j);
 return g;
}
V ext(V g,int a){int n=g.size();for(int x=a;x;x&=x-1)g[ix(x)]|=1<<n;g.push_back(a);return g;}
int reach(const V&g,int s,int b){
 int reached=b;
 while(b){int t=0;while(b){t|=g[ix(b)];b&=b-1;}b=t&s&~reached;reached|=b;}
 return reached;
}
bool p8(const V&g){
 int n=g.size();
 for(int s=255;s<(1<<n);){int deg1=0,t=s;
  for(;t;t&=t-1){int d=wt(g[ix(t)]&s);if(d==1)++deg1;else if(d!=2)break;}
  if(!t&&deg1==2&&reach(g,s,s&-s)==s)return true;
  int b=s&-s,v=s+b;s=v+(((v^s)/b)>>2);
 }
 return false;
}
int extract(int x,int s){int q=0,i=0;for(;s;s&=s-1,++i)if(x&(s&-s))q|=1<<i;return q;}
int code(const V&g,int s){int q=0,t=0,k=0;for(;s;s&=s-1){int b=s&-s;q|=extract(g[ix(b)],t)<<(k*(k-1)/2);t|=b;k++;}return q;}
using Tab=array<array<B,2>,64>;
vector<Tab>pairs(32768);bool usedTab[32768];V sub6;vector<array<S,64>>classes;array<S,12>bitv;
map<int,set<int>>one;
void tables(){array<int,8>p;iota(p.begin(),p.end(),0);do{
 if(p[0]>p[7])continue;int q=0;for(int i=1;i<8;i++){int u=min(p[i],p[i-1]),v=max(p[i],p[i-1]);q|=1<<(v*(v-1)/2+u);}
 pairs[q%32768][q>>15&63][q>>27]|=B(1)<<(q>>21&63);usedTab[q%32768]=true;
 one[q%2097152].insert(q>>21);
 }while(next_permutation(p.begin(),p.end()));
 for(int s=0;s<4096;s++)if(wt(s)==6){sub6.push_back(s);classes.emplace_back();for(int a=0;a<4096;a++)classes.back()[extract(a,s)].set(a);}
 for(int v=0;v<12;v++)for(int a=0;a<4096;a++)if(a>>v&1)bitv[v].set(a);
}
// Recover precisely the union of smallest post-propagation root domains.
S witnesses(const V&g){
 S good;good.set();
 for(int s=0;s<4096;s++)if(wt(s)==7){
  auto it=one.find(code(g,s));if(it!=one.end())for(int p:it->second){
   int b=0,z=s;for(int t=p;z;z&=z-1,t>>=1)if(t&1)b|=z&-z;
   int f=4095^s;for(int t=f;;t=(t-1)&f){good.reset(t|b);if(!t)break;}
  }
 }
 vector<pair<int,int>>blocks;for(int j=0;j<(int)sub6.size();j++){int k=code(g,sub6[j]);if(usedTab[k])blocks.emplace_back(j,k);}
 map<int,S>rows;
 auto row=[&](int a)->const S&{
  auto[it,added]=rows.try_emplace(a);
  if(added){S x,y;for(auto [j,k]:blocks){auto &q=pairs[k][extract(a,sub6[j])];
   for(int e=0;e<2;e++)for(B u=q[e];u;u&=u-1)(e?y:x)|=classes[j][__builtin_ctzll(u)];}
   it->second=~(x&y);it->second.set(a);}
  return it->second;
 };
 vector<S>d;
 for(int omit=0;omit<6;omit++){C c{};int j=0;
  for(int v=0;v<6;v++)if(v!=omit)c[j++]=v;int r=omit<5?7+omit:6;set<int>seen;
  auto go=[&](auto&&self,int i,int s,int esc)->void{
   if(i==5){if(!esc&&seen.insert(s).second){S v=good&bitv[r];for(int t=s;t;t&=t-1)v&=~bitv[ix(t)];d.push_back(v);}return;}
   for(int t=g[c[i]]|(1<<c[i]);t;t&=t-1){int b=t&-t;self(self,i+1,s|b,esc&~(g[ix(b)]|b));}
  };go(go,0,0,g[r]|(1<<r));
 }
 sort(d.begin(),d.end(),[](const S&a,const S&b){return a.count()<b.count();});
 vector<S>minima;
 for(auto&v:d){bool keep=true;for(auto&s:minima)if((s&~v).none()){keep=false;break;}if(keep)minima.push_back(v);}
 S live=good;
 for(;;){S old=live;for(auto&s:minima){S members=live&s;assert(members.any());S bad=live&~members;
  for(size_t a=members._Find_first();a<4096&&bad.any();a=members._Find_next(a))bad&=~row(a);
  live&=~bad;}if(live==old)break;}
 int best=4097;S result;for(auto&s:d){S v=s&live;int count=v.count();
 if(count<best){best=count;result.reset();}if(count==best)result|=v;}
 assert(best>0);return result;
}
struct CopRows{
 int n,full;vector<C>cs;V lookup;
 CopRows(int n):n(n),full((1<<n)-1){
  int lim=n*n*n*n*n;lookup.assign(lim,-1);C c;
  auto gen=[&](auto&&self,int i,int lo)->void{
   if(i==5){int k=cs.size();cs.push_back(c);C perm=c;do{
    int id=0;for(int v:perm)id=n*id+v;lookup[id]=k;
   }while(next_permutation(perm.begin(),perm.end()));return;}
   for(int v=lo;v<n;v++){c[i]=v;self(self,i+1,v);}
  };gen(gen,0,0);assert(find(lookup.begin(),lookup.end(),-1)==lookup.end());
 }
 V solve(const V&g){
  assert(reach(g,full,1)==full&&!p8(g));
  V nb=g;
  for(int v=0;v<n;v++)nb[v]|=1<<v;
  V expand(1<<n);for(int s=1;s<=full;s++)expand[s]=expand[s&(s-1)]|nb[ix(s)];
  int h=cs.size();V cur(h),future(h),dest(h),counts;
  for(int i=0;i<h;i++){int s=0;for(int c:cs[i])s|=nb[c];cur[i]=full&~s;}
  for(;;){int count=0;for(int i=0;i<h;i++){count+=wt(cur[i]);dest[i]=expand[cur[i]];}
   counts.push_back(count);
   if(!count)break;
   bool changed=false;
   for(int i=0;i<h;i++){int r=cur[i];
    // Intersection over all legal simultaneous moves. If already empty,
    // the unexamined destinations cannot restore any robber vertex.
    auto walk=[&](auto&&self,int j,int id)->void{
     if(j==5){r&=dest[lookup[id]];return;}
     for(int t=nb[cs[i][j]];t&&r;t&=t-1)self(self,j+1,n*id+ix(t));
    };if(r)walk(walk,0,0);future[i]=r;changed|=(r!=cur[i]);
   }
   if(!changed){
    cout<<"NONEMPTY FIXED POINT: "<<count<<" states; every row nonempty? "<<
     all_of(cur.begin(),cur.end(),[](int r){return r!=0;})<<endl;break;
   }
   cur.swap(future);
  }return counts;
 }
};
int main(){
 tables();set<int>reps;int m;while(cin>>m)reps.insert(m);
 CopRows small(12),larger(13);map<int,int>a,b;long long pop12=0,pop13=0;
 tuple<int,int,int,V>max12{},max13{};int ns=0,nh=0;
 for(m=0;m<1024;m++){
  V g=seed(m);if(p8(g))continue;
  auto p=small.solve(g);assert(p.back()==0);int depth=p.size()-1;
  ++ns;++a[depth];pop12+=p.front();max12=max(max12,make_tuple(depth,m,-1,p));
  if(!reps.count(m))continue;
  S wi=witnesses(g);
  for(size_t t=wi._Find_first();t<4096;t=wi._Find_next(t)){
   V h=ext(g,t);auto q=larger.solve(h);assert(q.back()==0);int k=q.size()-1;
   ++nh;++b[k];pop13+=q.front();max13=max(max13,make_tuple(k,m,(int)t,q));
  }
 }
 assert(ns==244&&nh==386);
 cout<<"all seed hosts "<<ns<<" rows each "<<small.cs.size()<<" total initial safe states "<<pop12<<" strict rounds histogram";
 for(auto [k,v]:a)cout<<' '<<k<<':'<<v;cout<<endl;
 cout<<"minimum-domain witness hosts "<<nh<<" rows each "<<larger.cs.size()<<" total initial safe states "<<pop13<<" strict rounds histogram";
 for(auto [k,v]:b)cout<<' '<<k<<':'<<v;cout<<endl;
 for(auto [depth,mask,t,p]:{max12,max13}){cout<<"example mask "<<mask<<" fresh "<<t<<" fixed-point sizes";for(int x:p)cout<<' '<<x;cout<<endl;}
}
'''
with TemporaryDirectory(prefix="p8-game-") as tmp:
    d=Path(tmp); (d/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "g++","-std=c++20","-O3","-march=native",str(d/"scan.cpp"),"-o",str(d/"scan")],check=True)
    subprocess.run([str(d/"scan")],input=" ".join(map(str,reps)),text=True,check=True,timeout=265)
```
