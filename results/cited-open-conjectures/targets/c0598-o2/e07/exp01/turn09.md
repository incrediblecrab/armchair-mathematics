```python
from pathlib import Path
import tempfile, subprocess

# Each line is a fold-free kernel from the completed core enumerations.
# The separate list is used only at ambient maximum degree seven.
kernels = r"""
I@OZCMgs?
K?CaZaLkeg\?
K@OZLVQjMi^?
K?DjdUsqmi^?
KBj?~?BHIPqF
K?CaZaLkeg\@
LsCO`KiJALhYRW
L?CPHPDQd`yWz?
L@OXYhbeLQyQxB
L@Oi`TS`{r[p}C
L??XQdcm]t\g|_
L@OZ?KhS\[ys}O
L?ChaTS`~o|S|O
L?C_hPBbMi\O{K
M?CaC?NKqiTPrC{G?
M?C_X`BTBOOZdIiK?
M@Q?xXUXSstKsYwd?
M?KqIPRWsirQhXii?
M@Q?wxdXdQtSsTsi?
M??HiidpbpvIugyo?
M???WgWXLQyRww~??
MBj@IQOHYTqZFwww?
M?CaYiLdbPuXyS{g?
M??GhLXYbgRJiilK?
MK??GTThQstSNOr__
M?TclOTIaFpe{B{K?
MK??GPRVDEtcNoro?
M?CaYhg[CZquiskw?
M@Q?xXSXCrtUssww?
N??XP`HSbGPJcihKWw?
N??XP`F]CNvEuozO]o?
N?CGjLwhlqWtuSy_]_G
NK??AlYVDLtYjWN_XoG
N@O??p__{JDrTefg[w?
N?]uf?N{?@aHGbPBp@w
N?a?GStTRIFRUiYk]W?
N?CaYhg[CZquiskw^_?
N??XQdc`~ovKugzO]o?
N@OWrDc`|TTgshtQ^A?
N??GjTsiliXTtS}_^_?
N?ChaTS`|RYp}Cyg]g?
N?CPITkjU[ULsk|O^O?
NBj@HGcQYTHWcZclQZ?
N?CXHOoPYTIW`ZalQZ?
N?QAjIXi_acTN@NAW@w
""".split()
seven = r"""
M?C_?kiRdcxl{[~_?
MG??WgWg}w|k|g}o?
M_C_X`L[cmTWtLyM?
M?CPHPDQdivSs{zK?
M?CPHPDQcfte|S}g?
M??GaMXYjhTXlS~_?
M?Ca?\pdlTYhyS~_?
MKN???@?gE@~S}g}?
M?CaC?NTRQQpic{w?
MK??GPRVDEtcNoro_
M??GiqWYjhTXlSxw?
M??GbLwhlqWtuS~_?
M??GjMepbpvIuW~_?
M?CGjLwhlqWtuS~_?
""".split()

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;using M=unsigned;using A=array<M,24>;
M B(int i){return 1u<<i;}M U(int n){return B(n)-1;}
int wt(M x){return __builtin_popcount(x);}int ix(M x){return __builtin_ctz(x);}
#define E(i,m) for(M _##i=(m);_##i;_##i&=_##i-1)if(int i=ix(_##i);true)
void add(A&a,int v,M x){a[v]=x;E(i,x)a[i]|=B(v);}
A decode(const string&s){A a{};int n=s[0]-63,k=0;assert(s.size()==1+(n*(n-1)/2+5)/6);
 for(int j=1;j<n;++j)for(int i=0;i<j;++i,++k)if((s[1+k/6]-63)&B(5-k%6)){a[j]|=B(i);a[i]|=B(j);}return a;}
int delta(const A&a,int n){int z=0;for(int i=0;i<n;++i)z=max(z,wt(a[i]));return z;}
bool fold(const A&a,int n){for(int i=0;i<n;++i)for(int j=0;j<n;++j)
 if(i!=j&&!(a[i]&~(a[j]|B(j))))return true;return false;}
bool conn(const A&a,int n){M q=1,s=1;while(q){int v=ix(q);q&=q-1;M z=a[v]&~s;s|=z;q|=z;}return s==U(n);}
bool chain(const A&a,int u,M no,int k){M c=a[u]&~no;if(k==1)return c;
 E(j,c)if(chain(a,j,no|a[u]|B(j),k-1))return true;return false;}
bool p6(const A&a,int n){for(int i=0;i<n;++i)if(chain(a,i,B(i),5))return true;return false;}
string canon(const A&a,vector<M> cells){
 while(true){vector<M> nc;for(M c:cells){if(!(c&(c-1))){nc.push_back(c);continue;}map<string,M> split;
 E(i,c){string k;for(M t:cells)k+=char(wt(a[i]&t));split[k]|=B(i);}for(auto&kv:split)nc.push_back(kv.second);}
 if(nc.size()==cells.size())break;cells.swap(nc);}
 int pos=-1,sz=100;for(int i=0;i<(int)cells.size();++i){int k=wt(cells[i]);if(k>1&&k<sz){sz=k;pos=i;}}
 if(pos<0){string s(1,char(63+cells.size()));int k=0,v=0;for(int j=1;j<(int)cells.size();++j)for(int i=0;i<j;++i){
 v=v*2+!!(a[ix(cells[i])]&cells[j]);if(++k==6){s+=char(63+v);v=k=0;}}if(k)s+=char(63+(v<<(6-k)));return s;}
 M c=cells[pos],done=0;string res;E(i,c){bool twin=false;E(j,done)if(!((a[i]^a[j])&~(B(i)|B(j)))){twin=true;break;}
 if(twin)continue;done|=B(i);auto t=cells;t[pos]^=B(i);t.insert(t.begin()+pos,B(i));auto s=canon(a,t);
 if(res.empty()||s<res)res=s;}return res;
}
// True iff at least one opening wins, with robber confined to the first h vertices.
bool two(const A&a,int n,int h){
 M l[24],s[24][24],z[24][24],t[24][24],rob=U(h);
 for(int i=0;i<n;++i)l[i]=a[i]|B(i);for(int i=0;i<n;++i)for(int j=0;j<=i;++j)s[i][j]=rob&~(l[i]|l[j]);
 while(true){for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];if(!v)return true;E(k,s[i][j])v|=a[k];z[i][j]=z[j][i]=v;}
 for(int i=0;i<n;++i)for(int j=0;j<n;++j){M v=rob;E(k,l[j])v&=z[i][k];t[i][j]=v;}
 bool ch=false;for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
 M v=s[i][j];E(k,l[i])v&=t[k][j];ch|=v!=s[i][j];s[i][j]=v;}if(!ch)return false;}
}
using T=vector<M>;
struct Count{long long cores=0,legal=0,endok=0,pok=0,sok=0;
 array<long long,8> deg{},game{},kept{};};
map<array<int,3>,Count> stats;
void outer(const string&key,int h,int D){
 A a=decode(key);auto &s=stats[{D,delta(a,h),fold(a,h)}];++s.cores;
 vector<pair<M,M>> p4;
 for(int i=0;i<h;++i)E(j,a[i])E(k,a[j]&~(a[i]|B(i)))
 E(l,a[k]&~(a[j]|a[i]|B(i)|B(j)))if(i<l)p4.emplace_back(B(i)|B(j)|B(k)|B(l),B(i)|B(l));
 M av=0;for(int i=0;i<h;++i)if(wt(a[i])<D)av|=B(i);
 T ms;set<T> prev;
 for(M x=av;x;x=(x-1)&av)if(wt(x)<D){
  ++s.legal;bool ok=true;for(auto[p,e]:p4){M y=p&x;if((e&y)&&!(y&(y-1))){ok=false;break;}}
  if(!ok)continue;++s.endok;A q=a;add(q,h+1,x|B(h));
  if(!p6(q,h+2)){++s.pok;if(!two(q,h+2,h)){++s.sok;ms.push_back(x);prev.insert({x});}}
 }
 sort(ms.begin(),ms.end());
 for(int k=2;k<=D&&!prev.empty();++k){
  set<T> next;
  for(const T&t:prev)for(M x:ms)if(x>=t.back()){
   T u=t;u.push_back(x);bool ok=true;
   for(int i=0;i<k-1;++i){T p=u;p.erase(p.begin()+i);if(!prev.count(p)){ok=false;break;}}
   if(!ok)continue;A q=a;for(int j=0;j<k;++j)add(q,h+1+j,u[j]|B(h));
   int n=h+k+1;if(delta(q,n)>D)continue;++s.deg[k];
   if(two(q,n,h))continue;++s.game[k];
   if(k==2){
    bool nonedge=!p6(q,n);q[h+1]|=B(h+2);q[h+2]|=B(h+1);
    bool edge=delta(q,n)<=D&&!p6(q,n)&&!two(q,n,h);
    if(!nonedge&&!edge)continue;
   }
   ++s.kept[k];next.insert(u);
   if(k==D){cout<<"FULL MASK COLLECTION "<<key;for(M y:u)cout<<" "<<y;cout<<endl;}
  }
  prev.swap(next);
 }
}
int main(){
 set<string> cat[16],kern[16],g7;string line;
 while(cin>>line){A a=decode(line);int h=line[0]-63;
 assert(conn(a,h)&&!fold(a,h)&&!p6(a,h)&&!two(a,h,h));
 assert(canon(a,{U(h)})==line);
 if(delta(a,h)==7){assert(h==14);g7.insert(line);}else{assert(delta(a,h)<=6);kern[h].insert(line);cat[h].insert(line);}}
 for(int h=10;h<=15;++h){map<int,int> ds;
  for(auto&key:cat[h]){A a=decode(key);assert(conn(a,h)&&!p6(a,h)&&!two(a,h,h));
   assert(fold(a,h)==!kern[h].count(key));++ds[delta(a,h)];
   if(h==15){outer(key,h,6);continue;}
   if(h==14&&kern[h].count(key))outer(key,h,7);
   // All inverse folds: the new vertex's nonempty open neighborhood
   // must fit in some old closed neighborhood, including for nonadjacent folds.
   M av=0;for(int i=0;i<h;++i)if(wt(a[i])<6)av|=B(i);
   vector<bool> seen(1<<h);
   for(int i=0;i<h;++i){M v=(a[i]|B(i))&av;for(M x=v;x;x=(x-1)&v){
    if(wt(x)>6||seen[x])continue;seen[x]=true;A q=a;add(q,h,x);
    if(!p6(q,h+1))cat[h+1].insert(canon(q,{U(h+1)}));}}
  }
  cout<<"ORDER "<<h<<" cores "<<cat[h].size()<<" folded "<<cat[h].size()-kern[h].size()<<" by degree";
  for(auto [d,n]:ds)cout<<" "<<d<<":"<<n;cout<<endl;
 }
 for(auto&key:g7)outer(key,14,7);
 for(auto&[k,s]:stats){
  cout<<"D,coredegree,fold "<<k[0]<<","<<k[1]<<","<<k[2]<<" cores "<<s.cores
      <<" singles(legal,endpoint,P6free,resistant) "<<s.legal<<","<<s.endok<<","<<s.pok<<","<<s.sok;
  for(int j=2;j<=k[0];++j)cout<<" k"<<j<<"(degree,game,paircompat) "<<s.deg[j]<<","<<s.game[j]<<","<<s.kept[j];cout<<endl;
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'q.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17','q.cpp','-o','q'],cwd=p,check=True)
    z=subprocess.run(['./q'],cwd=p,input='\n'.join(kernels+seven)+'\n',text=True,
                     capture_output=True,timeout=275)
    print(z.stdout, z.stderr, 'exit', z.returncode, flush=True)
```
