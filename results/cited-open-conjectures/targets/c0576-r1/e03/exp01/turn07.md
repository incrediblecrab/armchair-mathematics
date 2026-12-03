```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from shutil import which
from time import monotonic

# Anchor c_K=a-2. Distinct planes intersect K in at most a line.
# Off-K lines have b<=2. In each pencil through l in K put e_H=c_H-b_l
# for H!=K: e>=0 and sum e<=2. Expanding the finite tables gives
# P=C2(a-2)-sum_inside C2(b_l)-sum_inside b_l*[some e=2]
#     +(3-a)*n_outside_heavy+sum_outside_heavy sum_{H>=l}(c_H-2).
# Thus it suffices to retain the heavy heights and the damaging e=2
# marks, then take the least local closure. This can only decrease P.
# Its volume bounds any nef completion's volume from above.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <cstdlib>
using namespace std;
using A=array<int,256>;
vector<int> L,H,pts,I[256],J[256],inner;
int a,K,nhit=0;
long long nodes=0, fixedB=0, marks=0, neg=0;
int card(int x){return __builtin_popcount((unsigned)x);}
bool sub(int x,int y){return (x&y)==x;}
int C2(int x){return x*(x-1)/2;}
int C3(int x){return x*(x-1)*(x-2)/6;}
struct State {A h{};};
int V(const State &s){
 int v=a*a*a;
 for(int h:H) v-=s.h[h]*s.h[h]*s.h[h];
 for(int l:L){int b=s.h[l],k=I[l].size(),d=a+(k-1)*b;
  for(int h:I[l])d-=s.h[h];
  v+=(k-1)*b*b*b-3*d*b*b;
 }
 return v;
}
int P(const State &s){
 int v=C3(a-1);
 for(int h:H)v-=C3(s.h[h]);
 for(int l:L){int b=s.h[l],k=I[l].size(),d=a+(k-1)*b;
  for(int h:I[l])d-=s.h[h];
  v+=(k-1)*C3(b)+(1-d)*C2(b);
 }
 return v;
}
bool close(State &s){
 bool change;
 do{
  change=false;
  for(int h:H){
   int v=s.h[h];
   for(int p:pts)if(h&p){
    int n=0;for(int q:pts)if(q!=p&&(h&q))n+=s.h[p|q];v=max(v,n);
   }
   if(card(h)==4)for(int l:J[h])v=max(v,s.h[l]+s.h[h^l]);
   if(v>a-2 || (card(K&h)<2 && h!=K && v>2))return false;
   change|=v>s.h[h];s.h[h]=v;
  }
  for(int l:L){
   int k=I[l].size(),z=-a;for(int h:I[l])z+=s.h[h];
   int v=max(s.h[l],(max(0,z)+k-2)/(k-1));
   if(v>(sub(l,K)?a-3:2))return false;
   change|=v>s.h[l];s.h[l]=v;
  }
 }while(change);
 int b1=0,b2=0;
 for(int l:L){int b=s.h[l];if(b>b1){b2=b1;b1=b;}else b2=max(b2,b);}
 if(b1+b2>=a)return false;
 // Exact necessary packing cuts for [p,E]: after reserving the
 // incident line heights the positive residual plane demands on
 // disjoint subsets of E-p must fit in the remaining budget.
 for(int p:pts){
  int rem=a;for(int q:pts)if(q!=p)rem-=s.h[p|q];
  if(rem<0)return false;
  vector<pair<int,int>> d;
  for(int h:H)if(h&p){
   int v=s.h[h];for(int q:pts)if(q!=p && h&q)v-=s.h[p|q];
   if(v>rem)return false;
   if(v>0){for(auto [t,w]:d)if(!(h&t) && w+v>rem)return false;
           d.push_back({h^p,v});}
  }
 }
 // [empty,E], exact maximum weight disjoint packing of lines/planes.
 A dp{};for(int t=1;t<256;t++){
  int p=t&-t,v=dp[t^p];
  for(int l:L)if((l&p)&&sub(l,t))v=max(v,s.h[l]+dp[t^l]);
  for(int h:H)if((h&p)&&sub(h,t))v=max(v,s.h[h]+dp[t^h]);
  if(v>a)return false;
  dp[t]=v;
 }
 return V(s)>0;
}
void markdfs(const State &s,const A &B,int i){
 marks++;
 int lower=C2(a-2);
 for(int l:inner){
  int b=s.h[l];lower-=C2(b);
  bool found=false;for(int h:I[l])if(h!=K && s.h[h]==b+2)found=true;
  bool left=find(inner.begin()+i,inner.end(),l)!=inner.end();
  lower-=max(found?b:0,left && max(1,b)+2<=a-2?max(1,b):0);
 }
 for(int l:L)if(!sub(l,K)&&B[l]){
  lower+=3-a;for(int h:I[l])lower+=s.h[h]-2;
 }
 if(lower>=0)return;
 if(P(s)<0){
  neg++;
  if(nhit++<15){
   cout<<"CHECK "<<a<<" "<<K<<" "<<V(s)<<" "<<P(s)<<" ";
   for(int l:L)cout<<s.h[l]<<",";
   cout<<" ";for(int h:H)cout<<s.h[h]<<",";
   cout<<endl;
  }
  return;
 }
 if(i==(int)inner.size())return;
 int l=inner[i],b=max(1,s.h[l]);
 markdfs(s,B,i+1);
 if(b+2>a-2)return;
 for(int h:I[l])if(h!=K && s.h[h]<b+2){
  State t=s;t.h[l]=b;t.h[h]=b+2;
  if(!close(t))continue;
  bool ok=true;for(int j:L)if(t.h[j]>max(1,B[j]))ok=false;
  if(ok)markdfs(t,B,i+1);
 }
}
void dfs(const State &s,A &B,int next,int n){
 nodes++;
 bool exact=true;
 for(int i=0;i<(int)L.size();i++)if(s.h[L[i]]>max(1,B[L[i]])){
  if(i<next)return;
  exact=false;
 }
 if(exact&&n){fixedB++;markdfs(s,B,0);}
 for(int i=next;i<(int)L.size();i++){
  int l=L[i];
  for(int b=max(2,s.h[l]);b<=(sub(l,K)?a-3:2);b++){
   State t=s;t.h[l]=b;
   if(!close(t))continue;
   B[l]=b;dfs(t,B,i+1,n+1);B[l]=0;
  }
  if(s.h[l]>1 && !B[l])break;
 }
}
int main(int argc,char**argv){
 a=atoi(argv[1]); vector<int> pairs={17,34,68,136};
 for(int i=0;i<8;i++)pts.push_back(1<<i);
 for(int x:pairs)for(int y:pairs)if(x<y&&(x|y)!=85)H.push_back(x|y);
 for(int x=1;x<256;x++){
  if(card(x)==2)L.push_back(x);
  if(card(x)==3 && none_of(H.begin(),H.end(),[&](int h){return sub(x,h);}))H.push_back(x);
 }
 sort(H.begin(),H.end());
 for(int l:L)for(int h:H)if(sub(l,h)){I[l].push_back(h);J[h].push_back(l);}
 K=atoi(argv[2]);inner=J[K];State s;s.h[K]=a-2;A B{};
 assert(close(s));dfs(s,B,0,0);
 cout<<"DONE "<<a<<" "<<K<<" nodes "<<nodes<<" heavy "<<fixedB<<" marks "<<marks
     <<" negative_positive_relaxed "<<neg<<endl;
}
'''
from itertools import combinations, permutations, product
pairs=[17,34,68,136]
H=[p|q for p,q in combinations(pairs,2) if p|q!=85]
H+= [s for s in range(256) if s.bit_count()==3 and not any(s&h==s for h in H)]
def orbit(h):
    for pi in permutations(range(4)):
        if {pi[0],pi[2]}!={0,2}:continue
        for f in product(range(2),repeat=4):
            yield sum(1<<(pi[i%4]+4*((i//4)^f[i%4])) for i in range(8) if h>>i&1)
Ks=sorted(h for h in H if h==min(orbit(h)))
print("plane orbit reps",Ks,flush=True)
start=monotonic()
with TemporaryDirectory() as td:
    src=Path(td)/"test.cpp";exe=Path(td)/"test"
    src.write_text(cpp)
    run([which("g++") or "clang++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    for a in range(6,10):
        for k in Ks:
            rem=258-(monotonic()-start)
            if rem<=1:break
            try:
                r=run([str(exe),str(a),str(k)],capture_output=True,text=True,timeout=rem,check=True)
                print(r.stdout.strip(),flush=True)
            except TimeoutExpired as e:
                print("partial anchor",a,k,(e.stdout or b"").decode()[:2000],flush=True)
                break
        else:continue
        break
```
