```python
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic

# Self-contained: no files from earlier runs are needed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using Word=vector<int>;
constexpr int H=12;
struct Split{int mask;};
struct OverBudget{};
int len(int z){return (z>>1)&255;}
int mask(int z){return z>>9;}
int first(int z){return z&1;}
int last(int z){return first(z)^((len(z)-1)&1);}
int chunk(int n,int m,int s){assert(n>=0 && n<256);return (m<<9)+(n<<1)+s;}
void check(int z){if(len(z)==0 && mask(z))throw Split{mask(z)};}
int length(const Word&w){int n=0;for(int z:w)n+=z<0?1:len(z);return n;}
Word anchor(Word w){for(int&z:w)if(z>=0)z&=511;return w;}
string spell(const Word&w){
 string s;
 for(int z:w)if(z<0)s+='b';else for(int i=0;i<len(z);++i)s+="ac"[first(z)^(i&1)];
 return s.empty()?"e":s;
}

// In D3 *_<b> D3 each factor has right-coset transversal 1,d,bd.
// Thus the non-b letters alternate, with at most one b in every gap.
// Normalization needs only ss -> e and dbd -> bdb, so this unique form
// is geodesic. A chunk carries length n + 2 sum_{r in mask} e_r.
struct Normal{
 Word w; int loss=0,limit;
 explicit Normal(int lim):limit(lim){}
 void cancel(){loss+=2;if(loss>limit)throw OverBudget{};}
 void b(){
   if(!w.empty()&&w.back()==-1){cancel();w.pop_back();}
   else w.push_back(-1);
 }
 void raw(int z){
   check(z);if(!len(z))return;
   if(w.empty()||w.back()==-1){w.push_back(z);return;}
   int u=w.back();assert(last(u)!=first(z) && !(mask(u)&mask(z)));
   w.back()=chunk(len(u)+len(z),mask(u)|mask(z),first(u));
 }
 void run(int z){
   for(;;){
     check(z);if(!len(z))return;
     bool tail=!w.empty()&&w.back()==-1;
     int k=int(w.size())-1-int(tail);
     if(k<0||last(w[k])!=first(z)){raw(z);return;}
     int u=w[k],s=first(z);
     if(tail)w.pop_back();else cancel();
     w.pop_back();
     int rem=u-2;check(rem);if(len(rem))w.push_back(rem);
     if(tail){b();raw(chunk(1,0,s));b();}
     z=(z-2)^1;
   }
 }
 void put(int z){if(z<0)b();else run(z);}
};
struct Hash{
 size_t operator()(const Word&w)const{
   size_t h=w.size();for(int z:w)h=(h^(z+2))*1000000007ULL;return h;
 }
};
struct Vertex{Word w;int up=0,det=0;bool above=false;};
struct Counts{long long vertices=0,positive=0,qualifying=0,bad=0;};
using Result=array<Counts,H+1>;

Result evaluate(array<int,3> a,int active){
 Normal top(8);
 for(int k=0;k<3;++k){
   if(k)top.b();
   top.run(chunk(2*a[k],active&(1<<k),k==1));
 }
 int N=length(top.w);
 assert(N==2*(a[0]+a[1]+a[2])+2-2*(a[1]==1));
 assert(a[1]>=2 || !(active&2));
 array<vector<Vertex>,H+1> levels;
 array<unordered_map<Word,int,Hash>,H+1> ids;
 levels[0].push_back({top.w});
 Result res{};
 for(int h=0;h<=H;++h){
   // Distinct anchors must stay distinct throughout this orthant. For
   // each b coordinate, certify that increasing its anchor position
   // never decreases any variable coefficient. Equality of group
   // elements is equality of these coordinates, first letter and shape.
   map<array<int,3>,map<int,int>> locations;
   for(const auto&v:levels[h]){
     int nb=count(v.w.begin(),v.w.end(),-1),s=2;
     for(int z:v.w)if(z>=0){s=first(z);break;}
     int pos=0,seen=0,r=0;
     for(int z:v.w){
       if(z>=0){pos+=len(z);assert(!(seen&mask(z)));seen|=mask(z);}
       else if(active)locations[{nb,s,r++}][pos]|=1<<seen;
     }
     assert(seen==active);
   }
   for(const auto&g:locations){
     int prev=0;
     for(const auto&p:g.second){
       int next=0;
       for(int m=0;m<8;++m)if((p.second>>m)&1){
         if(prev&~m)throw Split{prev&~m};
         next|=m;
       }
       prev|=next;
     }
   }
   for(const auto&y:levels[h]){
     int q=y.up-h;assert(q>=0);
     auto& row=res[h];++row.vertices;row.positive+=q>0;
     if(!q&&y.above){
       ++row.qualifying;
       if(!y.det){
         ++row.bad;
         cout<<"REPLAY i,j,k "<<a[0]<<" "<<a[1]<<" "<<a[2]
             <<" w "<<spell(top.w)<<" x "<<spell(y.w)<<" corank "<<h<<endl;
         exit(2);
       }
     }
     int budget=H-h;if(!budget)continue;
     vector<pair<int,int>> emitted;
     auto edge=[&](Word&& w,int cost){
       auto& ix=ids[h+cost];auto& dest=levels[h+cost];
       auto [it,ins]=ix.emplace(anchor(w),int(dest.size()));
       if(ins)dest.push_back({std::move(w)});
       Vertex& x=dest[it->second];
       if(!ins && x.w!=w){
         int diff=0;assert(x.w.size()==w.size());
         for(size_t j=0;j<w.size();++j)if(w[j]>=0)diff|=mask(w[j])^mask(x.w[j]);
         assert(diff);throw Split{diff};
       }
       emitted.emplace_back(cost,it->second);
       ++x.up;x.det+=(q>0);
       if(cost==1 && (y.above||q>0))x.above=true;
     };
     const Word&w=y.w;
     for(int i=0;i<int(w.size());++i){
       int z=w[i];
       auto remove=[&](int left,int right){
         Normal u(budget-1);
         try{
           u.w.assign(w.begin(),w.begin()+i);
           if(z>=0){u.run(left);u.run(right);}
           for(int j=i+1;j<int(w.size());++j)u.put(w[j]);
           int cost=1+u.loss;
           assert(length(u.w)==N-h-cost);
           edge(std::move(u.w),cost);
         }catch(OverBudget&){}
       };
       if(z<0){remove(0,0);continue;}
       int d=len(z),m=mask(z),s=first(z);
       // At distance p from the nearer end, deletion cancels at least p
       // pairs inside the run, irrespective of all other letters.
       if(m&&d<2*((budget+1)/2))throw Split{m};
       for(int p=0;2*p+1<=budget && 2*p<d;++p){
         remove(chunk(p,0,s),chunk(d-p-1,m,s^((p+1)&1)));
         if(2*p+1<d)remove(chunk(d-p-1,m,s),chunk(p,0,s^((d-p)&1)));
       }
     }
     sort(emitted.begin(),emitted.end());
     assert(adjacent_find(emitted.begin(),emitted.end())==emitted.end());
   }
 }
 return res;
}
long long regions[2][8]{},attempts=0;
array<int,3> maxima{};
Result totals[2]{};
void decide(array<int,3> a,int active){
 ++attempts;
 try{
   Result r=evaluate(a,active);
   int reduced=(a[1]>=2);
   ++regions[reduced][active];
   for(int k=0;k<3;++k)maxima[k]=max(maxima[k],a[k]);
   for(int h=0;h<=H;++h){
     auto& v=totals[reduced][h];
     v.vertices+=r[h].vertices;v.positive+=r[h].positive;
     v.qualifying+=r[h].qualifying;v.bad+=r[h].bad;
   }
   if(active==7){
     cout<<"Fully variable orthant starts "<<a[0]<<","<<a[1]<<","<<a[2]<<endl;
     for(int h=8;h<=H;++h)
       cout<<"bulk "<<h<<" vertices/positive/qualifying "<<r[h].vertices
           <<"/"<<r[h].positive<<"/"<<r[h].qualifying<<endl;
   }
 }catch(Split e){
   assert(active&e.mask);
   int k=0;while(!(active&e.mask&(1<<k)))++k;
   decide(a,active^(1<<k)); // e_k=0
   ++a[k];assert(a[k]<80);
   decide(a,active);        // e_k>=1, translated down by one
 }
}
int main(){
 decide({1,1,1},5); // normalized j=1 tops, although displayed words are not reduced
 decide({1,2,1},7); // all reduced parameters
 for(int r=0;r<2;++r){
   cout<<(r?"j>=2 reduced":"j=1 normalized")<<" regions in mask order:";
   for(auto n:regions[r])cout<<" "<<n;
   cout<<endl;
   for(int h=0;h<=H;++h){
     auto v=totals[r][h];
     cout<<h<<" "<<v.vertices<<" "<<v.positive<<" "<<v.qualifying<<" "<<v.bad<<endl;
   }
 }
 cout<<"attempts "<<attempts<<" maximum anchors "<<maxima[0]<<" "<<maxima[1]<<" "<<maxima[2]<<endl;
}
'''
with TemporaryDirectory(prefix="lookup_band_") as tmp:
    cpp, exe = Path(tmp)/"band.cpp", Path(tmp)/"band"
    cpp.write_text(src)
    run(["g++", "-std=c++17", "-O3", str(cpp), "-o", str(exe)], check=True)
    start = monotonic()
    run([str(exe)], check=True, timeout=275)
    print("Joint decision seconds:", round(monotonic()-start, 2))
```
