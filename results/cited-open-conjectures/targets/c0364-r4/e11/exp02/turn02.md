```python
import subprocess, tempfile
from pathlib import Path

# Quotient the clipped profiles by permutations and 180-degree rotations
# of their disconnected components. Both preserve the skew Schur function
# at every horizontal stretch. Retain orbit sizes for raw-profile totals.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<int>;
using Dist=vector<pair<int,int>>;
using Key=pair<U,U>;
struct Hash {
 size_t operator()(const Key& k) const {
   U t=k.second*11400714819323198485ull;
   return (k.first*14029467366897019727ull)^(t^(t>>33));
 }
};
struct Node { U old,now; bool ready=false; vector<Dist> tr; };
struct Engine {
 V cap; int n; unordered_map<Key,int,Hash> ids; deque<Node> nodes;
 Engine(V c):cap(c),n(c.size()){id(0,0);}
 U pack(const V& a) const {
   U v=0; for(int j=0;j<n;j++) v |= U(a[j])<<(6*j); return v;
 }
 int id(U a,U b){
   auto p=ids.emplace(Key(a,b),int(nodes.size()));
   if(p.second) nodes.push_back({a,b,false,{}});
   return p.first->second;
 }
 void build(int ix) {
   Node& v=nodes[ix]; if(v.ready)return;
   v.ready=true; v.tr.resize(cap[0]+1);
   V hi(n),pr(n),now(n);
   for(int j=0;j<n;j++){
     now[j]=(v.now>>(6*j))&63;
     pr[j]=now[j]-int((v.old>>(6*j))&63);
     hi[j]=(j?min(cap[j],now[j-1]):cap[j])-now[j];
   }
   auto rec=[&](auto&& self,int j,int sum,int above,int need,U val)->void{
     if(j==n){
       if(sum) v.tr[sum].push_back({need,id(v.now,val)});
       return;
     }
     for(int x=0;x<=hi[j];x++)
       self(self,j+1,sum+x,above+pr[j],max(need,sum+x-above),
            val+(U(x)<<(6*j)));
   };
   rec(rec,0,0,0,0,v.now);
 }
 Dist step(const Dist& s,int t,int g) {
   if(t>cap[0])return {};
   Dist out;
   for(auto [i,m]:s){
     build(i);
     for(auto [need,idx]:nodes[i].tr[t])
       if(need<=g)out.push_back({idx,m});
   }
   sort(out.begin(),out.end());
   int k=0;
   for(auto [idx,m]:out){
     if(k && out[k-1].first==idx)out[k-1].second=min(3,out[k-1].second+m);
     else out[k++]={idx,m};
   }
   out.resize(k);return out;
 }
 int count(const Dist& s,U target){
   int v=0;
   for(auto [ix,m]:s) if(nodes[ix].now==target)v=min(3,v+m);
   return v;
 }
};
using Clock=chrono::steady_clock;
auto started=Clock::now();
double elapsed(){return chrono::duration<double>(Clock::now()-started).count();}
struct Stop{};
void pv(const V& a){cout<<"[";for(int x:a)cout<<x<<",";cout<<"]";}
struct Scan {
 int q,d,sz; V P,Q,C,T,rows,gaps;vector<V> comps;
 Engine base,mix; U p,f,m;
 long long checked=0,nodes=0,raw[2]={},rep[2]={};
 static V endpoint(int q,int d,bool last) {
   V r(q+1,d);r[0]+=!last;r.back()=last;return r;
 }
 static V combine(V a,const V& b,bool plus){
   for(size_t j=0;j<a.size();j++)a[j]=plus?a[j]+b[j]:max(a[j],b[j]);
   return a;
 }
 Scan(int q,int d):q(q),d(d),sz(q*d+1),
   P(endpoint(q,d,false)),Q(endpoint(q,d,true)),C(combine(P,Q,false)),
   T(combine(P,Q,true)),base(C),mix(T),p(base.pack(P)),f(base.pack(Q)),m(mix.pack(T)){}
 bool canonical(){
   const V& c=comps.back();
   if(lexicographical_compare(c.rbegin(),c.rend(),c.begin(),c.end()))return false;
   return comps.size()<2 || comps[comps.size()-2]<=c;
 }
 long long orbit(){
   long long w=1;
   int k=0,mult=0;
   for(const auto& c:comps){
     mult=(k && comps[k-1]==c)?mult+1:1;
     w=w*(++k)/mult;
     if(!equal(c.begin(),c.end(),c.rbegin()))w*=2;
   }
   return w;
 }
 void visit(int left,const Dist& s){
   if((++nodes&65535)==0 && elapsed()>245)throw Stop();
   bool ok=comps.empty()||canonical();
   if(!left){
     if(!ok)return;
     ++checked;
     int a=base.count(s,p),b=base.count(s,f);
     if(!((a==1&&b==2)||(a==2&&b==1)))return;
     Dist z={{0,1}};
     for(size_t i=0;i<rows.size();i++) z=mix.step(z,2*rows[i],2*gaps[i]);
     int L=mix.count(z,m);
     if(L!=2){
       cout<<"WITNESS (L capped at 3) "<<q<<" "<<d<<" "<<a<<" "<<b<<" "<<L<<" rows ";pv(rows);
       cout<<" gaps including first ";pv(gaps);cout<<endl;exit(0);
     }
     ++rep[a-1];raw[a-1]+=orbit();
     return;
   }
   int prev=rows.empty()?0:rows.back();
   for(int t=1;t<=min(left,d);t++){
     for(int h=0;h<=min(t,prev);h++){
       if(!h&&!ok)continue;
       int g=t-h;
       if(int(rows.size())>=q) {
         int shift=g;
         for(int j=1;j<q;j++)shift+=gaps[gaps.size()-j];
         if(shift<t)continue;
       }
       Dist st=base.step(s,t,g);if(st.empty())continue;
       rows.push_back(t);gaps.push_back(g);
       if(h){comps.back().push_back(h);comps.back().push_back(t);}
       else comps.push_back(V{t});
       visit(left-t,st);
       if(h){comps.back().pop_back();comps.back().pop_back();}
       else comps.pop_back();
       rows.pop_back();gaps.pop_back();
     }
   }
 }
 void run(){
   try{visit(sz,{{0,1}});}
   catch(Stop&){cout<<"PARTIAL ";line();throw;}
   cout<<"COMPLETE ";line();
 }
 void line(){
   cout<<"q,d="<<q<<","<<d<<" endpoint-positive-prefix leaves="<<checked
       <<" hits(1:2,2:1) orbits="<<rep[0]<<","<<rep[1]
       <<" raw="<<raw[0]<<","<<raw[1]
       <<" seconds_total="<<int(elapsed())<<endl;
 }
};
int main(){
 vector<pair<int,int>> jobs={{2,2},{2,5},{5,2},{3,3},
 {3,4},{4,3},{2,6},{6,2},{3,5},{5,3},{4,4},
 {2,7},{7,2},{2,8},{8,2},{3,6},{6,3},{4,5},{5,4},
 {2,9},{9,2},{3,7},{7,3},{4,6},{6,4},{5,5}};
 try{for(auto [q,d]:jobs)Scan(q,d).run();}catch(Stop&){}
}
'''
with tempfile.TemporaryDirectory() as td:
    path = Path(td)
    (path/'scan.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3',str(path/'scan.cpp'),'-o',str(path/'scan')],check=True)
    subprocess.run([str(path/'scan')],check=True,timeout=265)
```
