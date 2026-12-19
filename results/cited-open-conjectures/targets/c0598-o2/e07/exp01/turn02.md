```python
from pathlib import Path
import subprocess, tempfile
w = Path("order22_run")
w.mkdir(exist_ok=True)
(w/"base.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint32_t;
using A=array<M,24>;
int pc(M a){return __builtin_popcount(a);}
int ix(M a){return __builtin_ctz(a);}
M lb(M a){return a&-a;}
M bit(int i){return M(1)<<i;}
M all(int n){return bit(n)-1;}
#define EACH(i,m) for(M _##i=(m);_##i;_##i^=lb(_##i)) if(int i=ix(_##i);true)
void link(A &a,int i,int j){a[i]|=bit(j);a[j]|=bit(i);}
void extend(A &a,int j,M x){a[j]=x;EACH(i,x)a[i]|=bit(j);}
void undo(A &a,int j){EACH(i,a[j])a[i]^=bit(j);a[j]=0;}
bool pathfrom(const A&a,int u,M forbid,int left){
 if(!left)return true;
 M c=a[u]&~forbid;if(left==1)return c;
 EACH(j,c)if(pathfrom(a,j,forbid|a[u]|bit(j),left-1))return true;
 return false;
}
bool p6(const A&a,int n){
 for(int i=0;i<n;++i)if(pathfrom(a,i,bit(i),5))return true;
 return false;
}
M comp(const A&a,M rem){
 M q=lb(rem),s=q;
 while(q){int v=ix(q);q^=bit(v);M t=a[v]&rem&~s;s|=t;q|=t;}
 return s;
}
bool dismantle(const A&a,M s){
 while(s&(s-1)){
  M rem=0;
  EACH(i,s){M v=a[i]&s;EACH(j,v)if(!(v&~(a[j]|bit(j)))){rem=bit(i);break;}
             if(rem)break;}
  if(!rem)return false;s^=rem;
 }
 return true;
}
bool hardcomp(const A&a,M s){
 while(s){M k=comp(a,s);if(!dismantle(a,k))return true;s^=k;}
 return false;
}
string code(const A&a,const vector<int>&p){
 string s;int k=0,v=0;
 for(int j=1;j<(int)p.size();++j)for(int i=0;i<j;++i){
  v=2*v+!!(a[p[i]]&bit(p[j]));if(++k==6){s+=char(63+v);v=k=0;}
 }
 if(k)s+=char(63+(v<<(6-k)));return s;
}
string ir(const A&a,vector<M> cells){
 while(true){
  bool changed=false;vector<M> next;
  for(M c:cells){
   if(!(c&(c-1))){next.push_back(c);continue;}
   map<string,M> split;
   EACH(i,c){string key;for(M t:cells)key+=char(pc(a[i]&t));split[key]|=bit(i);}
   for(auto &kv:split)next.push_back(kv.second);
   changed|=split.size()>1;
  }
  cells.swap(next);if(!changed)break;
 }
 int pos=-1,sz=100;
 for(int i=0;i<(int)cells.size();++i){int k=pc(cells[i]);if(k>1 && k<sz){sz=k;pos=i;}}
 if(pos<0){vector<int> p;for(M c:cells)p.push_back(ix(c));return code(a,p);}
 M c=cells[pos],done=0;string best;
 EACH(i,c){
  bool twin=false;EACH(j,done)if(!((a[i]^a[j])&~(bit(i)|bit(j)))){twin=true;break;}
  if(twin)continue;done|=bit(i);auto b=cells;b[pos]^=bit(i);b.insert(b.begin()+pos,bit(i));
  string s=ir(a,b);if(best.empty()||s<best)best=s;
 }
 return best;
}
string canon(const A&a,int n){return char(63+n)+ir(a,{all(n)});}
A decode(const string&s){
 A a{};int n=s[0]-63,k=0;for(int j=1;j<n;++j)for(int i=0;i<j;++i,++k)
 if(((s[1+k/6]-63)>>(5-k%6))&1)link(a,i,j);return a;
}
''')
(w/"seeds.cpp").write_text(r'''
#include "base.hpp"
int main(int argc,char**argv){
 int d=stoi(argv[1]),f=stoi(argv[2]);
 vector<A> prev(1);
 for(int n=1;n<=f;++n){
  vector<A> next;unordered_set<string> keys;ofstream out("F"+to_string(n)+"d"+to_string(d));
  int k=0;
  for(A&a:prev){
   M avail=0;int md=d;
   for(int i=0;i<n-1;++i){int deg=pc(a[i]);md=min(md,deg);if(deg<d)avail|=bit(i);}
   for(M x=avail;;x=(x-1)&avail){
    int dx=pc(x);
    if(dx<=d && dx<=md+1){
     bool good=true;
     for(int i=0;i<n-1 && good;++i)good=pc(a[i])+!!(x&bit(i))>=dx;
     if(good){
      extend(a,n-1,x);
      if(!p6(a,n) && (n<f || hardcomp(a,all(n)))){
       string key=canon(a,n);
       if(keys.insert(key).second){
        if(n<f)next.push_back(a);
        if(hardcomp(a,all(n))){out<<key<<'\n';++k;}
       }
      }
      undo(a,n-1);
     }
    }
    if(!x)break;
   }
  }
  cerr<<" "<<n<<":"<<keys.size()<<"/"<<k;prev.swap(next);
 }
 cerr<<"\n";
}
''')
subprocess.run(["g++","-std=c++17","-O3","seeds.cpp","-o","seeds"],cwd=w,check=True)
for d,f in [(7,6),(6,8),(5,9),(4,10),(3,11)]:
    z=subprocess.run(["./seeds",str(d),str(f)],cwd=w,capture_output=True,text=True,timeout=70)
    print("degree",d,"orders: generated/non-cop-win-component seeds",z.stderr.strip(),flush=True)
```

