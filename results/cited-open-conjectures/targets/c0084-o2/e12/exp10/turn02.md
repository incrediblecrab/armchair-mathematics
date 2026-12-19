```python
from pathlib import Path
from tempfile import gettempdir
from subprocess import run
from hashlib import sha256

# Each positive chunk is an alternating a,c run. Its length is
# (base length) + 2*sum(e_r for r in its mask), independently e_r >= 0.
# A negative chunk is b. Canonical form: ignoring b, the letters alternate,
# with at most one b in any gap. This is the amalgam right-transversal
# normal form (nonidentity syllable representatives d,bd; tail 1 or b).
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using K=vector<int>;
int base(int z){return (z>>1)&255;}
int maskof(int z){return z>>9;}
int fst(int z){return z&1;}
int last(int z){return fst(z)^((base(z)-1)&1);}
int ch(int n,int m,int s){assert(n>=0 && n<256);return m*512+n*2+s;}
struct Split{int m;};
void nonamb(int z){if(z>=0 && !base(z) && maskof(z))throw Split{maskof(z)};}
struct Long{};
struct Norm{
 K v;int lost=0,limit;
 Norm(int h):limit(h){}
 void loss(){lost+=2;if(lost>limit)throw Long{};}
 void b(){if(!v.empty() && v.back()==-1){loss();v.pop_back();}else v.push_back(-1);}
 void raw(int z){
   nonamb(z);if(!base(z))return;
   if(v.empty()||v.back()==-1)v.push_back(z);
   else{int u=v.back();assert(last(u)!=fst(z) && !(maskof(u)&maskof(z)));
     v.back()=ch(base(u)+base(z),maskof(u)|maskof(z),fst(u));}
 }
 void run(int z){
   while(true){
     nonamb(z);if(!base(z))return;
     bool tail=!v.empty() && v.back()==-1;
     int k=int(v.size())-1-tail;
     if(k<0 || last(v[k])!=fst(z)){raw(z);return;}
     int u=v[k],s=fst(z);
     if(!tail)loss();
     if(tail)v.pop_back();
     v.pop_back();
     int rem=u-2;nonamb(rem);
     if(base(rem))v.push_back(rem);
     if(tail){b();raw(ch(1,0,s));b();}
     z=(z-2)^1;
   }
 }
 void put(int z){if(z<0)b();else run(z);}
};
int length(const K& v){int a=0;for(int z:v)a+=z<0?1:base(z);return a;}
K bare(K v){for(int& z:v)if(z>=0)z&=511;return v;}
string spell(const K&v){string w;for(int z:v)if(z<0)w+='b';else for(int i=0;i<base(z);++i)w+=(fst(z)^(i&1))?'c':'a';return w.empty()?"e":w;}
struct Hash{size_t operator()(const K&v)const{size_t h=v.size();for(int z:v)h=(h^(z+2))*1000000007ULL;return h;}};
struct V{K w;int up=0,det=0;bool above=false;};
struct Stats{long long v=0,p=0,qual=0,bad=0;};
using Results=array<Stats,13>;
int H;
Results calc(array<int,3> abc,int active){
 K input;
 for(int k=0;k<3;++k){if(k)input.push_back(-1);input.push_back(ch(2*abc[k],active&(1<<k),k==1));}
 Norm top(30);for(int z:input)top.put(z);
 const int N=length(top.v);
 vector<vector<V>> levels(H+1);
 vector<unordered_map<K,int,Hash>> ids(H+1);
 levels[0].push_back({top.v});
 Results res{};
 for(int h=0;h<=H;++h){
   auto&vs=levels[h];
   // Certify injectivity on the entire parameter orthant. Distinct base
   // vertices of equal length and identical gap pattern shape differ at
   // some b coordinate. At each coordinate the prefix masks must be
   // nondecreasing with the distinct base coordinates. Then expansion
   // can only increase such a strict separation.
   map<array<int,4>,map<int,int>> locations;
   for(auto&y:vs){
     int nb=count(y.w.begin(),y.w.end(),-1),s=2;
     for(int z:y.w)if(z>=0){s=fst(z);break;}
     int pos=0,mask=0,r=0;
     for(int z:y.w){
       if(z>=0){pos+=base(z);assert(!(mask&maskof(z)));mask|=maskof(z);}
       else if(active){int &a=locations[{nb,s,r++,h}][pos];a|=1<<mask;}
     }
     assert(mask==active);
   }
   for(auto &g:locations){int prev=0;
     for(auto &p:g.second){int next=0;
       for(int m=0;m<8;++m)if((p.second>>m)&1){
         if(prev&~m)throw Split{prev&~m};
         next|=m;
       }prev|=next;
     }
   }
   for(const V&y:vs){
     int q=y.up-h;assert(q>=0);
     ++res[h].v;res[h].p+=q>0;
     if(!q && y.above){++res[h].qual;if(!y.det)++res[h].bad;}
     int budget=H-h;if(!budget)continue;
     auto edge=[&](K&& w,int cost){
       auto& ixs=ids[h+cost];K key=bare(w);
       auto [it,ins]=ixs.emplace(key,(int)levels[h+cost].size());
       if(ins)levels[h+cost].push_back({std::move(w)});
       V&x=levels[h+cost][it->second];
       if(!ins && x.w!=w){
         int diff=0;assert(x.w.size()==w.size());
         for(size_t i=0;i<w.size();++i)if(w[i]>=0)diff|=maskof(w[i])^maskof(x.w[i]);
         assert(diff);throw Split{diff};
       }
       ++x.up;x.det+=q>0;
       if(cost==1 && (q>0 || y.above))x.above=true;
     };
     const K&a=y.w;
     for(int i=0;i<(int)a.size();++i){
       int z=a[i];
       auto del=[&](int left,int right){
         Norm n(budget-1);
         try{
           n.v.assign(a.begin(),a.begin()+i);
           if(z>=0){n.run(left);n.run(right);}
           for(int j=i+1;j<(int)a.size();++j)n.put(a[j]);
           int cost=1+n.lost;
           assert(length(n.v)==N-h-cost);
           edge(std::move(n.v),cost);
         }catch(Long&){}
       };
       if(z<0){del(0,0);continue;}
       int d=base(z),m=maskof(z),s=fst(z);
       // A deletion p letters from the nearer endpoint cancels at least p
       // pairs. For a variable run insist that its two tested ends are
       // disjoint for EVERY specialization.
       if(m && d<2*((budget+1)/2))throw Split{m};
       for(int p=0;2*p+1<=budget && 2*p<d;++p){
         del(ch(p,0,s),ch(d-p-1,m,s^((p+1)&1)));
         if(2*p+1<d)del(ch(d-p-1,m,s),ch(p,0,s^((d-p)&1)));
       }
     }
   }
 }
 for(int h=0;h<=H;++h)if(res[h].bad){
   cout<<"REPLAY "<<abc[0]<<" "<<abc[1]<<" "<<abc[2]<<" corank "<<h<<endl;
   for(auto&x:levels[h])if(x.up==h && x.above && !x.det)cout<<"source "<<spell(x.w)<<endl;
   exit(2);
 }
 return res;
}
long long regions[8]{},splits[3]{},attempts=0;int maxlo[3]{};
Results counts{},redcounts{};
void solve(array<int,3> abc,int active){
 ++attempts;
 try{Results r=calc(abc,active);
   ++regions[active];for(int i=0;i<3;++i)maxlo[i]=max(maxlo[i],abc[i]);
   for(int h=0;h<=H;++h){auto add=[&](Stats&a){a.v+=r[h].v;a.p+=r[h].p;a.qual+=r[h].qual;a.bad+=r[h].bad;};add(counts[h]);if(abc[1]>1)add(redcounts[h]);}
 }catch(Split e){
   assert((e.m&active)!=0);int k=0;
   while(!((e.m&active)>>k&1))++k;
   ++splits[k];solve(abc,active^(1<<k));++abc[k];assert(abc[k]<80);solve(abc,active);
 }
}
int main(int argc,char**argv){
 H=atoi(argv[1]);assert(H<=12);
 int lo=argc>2?atoi(argv[2]):1,hi=argc>3?atoi(argv[3]):0;
 if(hi){for(int i=lo;i<=hi;++i)for(int j=1;j<=hi;++j)for(int k=1;k<=hi;++k)solve({i,j,k},0);}
 else solve({1,lo,1},7);
 cout<<"H "<<H<<" attempts "<<attempts<<" regions by mask";for(auto v:regions)cout<<" "<<v;
 cout<<" max lower endpoints";for(auto v:maxlo)cout<<" "<<v;
 cout<<" splits";for(auto v:splits)cout<<" "<<v;cout<<endl;
 for(int h=0;h<=H;++h)cout<<h<<": all anchor vertices/positives/qualifying/bad "<<counts[h].v<<"/"<<counts[h].p<<"/"<<counts[h].qual<<"/"<<counts[h].bad
 <<" reduced-anchor vertices/positives/qualifying "<<redcounts[h].v<<"/"<<redcounts[h].p<<"/"<<redcounts[h].qual<<endl;
}
'''
folder = Path(gettempdir()) / ("lookup_runs_"+sha256(src.encode()).hexdigest()[:16])
folder.mkdir(exist_ok=True)
cpp, exe = folder/"band.cpp", folder/"band"
cpp.write_text(src)
run(["g++","-std=c++17","-O3","-o",str(exe),str(cpp)],check=True)
print("engine",exe,flush=True)
for args in (["7","1","3"], ["8","2"], ["9","2"]):
    run([str(exe),*args],check=True)
```
