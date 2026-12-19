```python
import shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# At k=4 test every integral eight-atom boundary law, not just one per
# triangle type. Color permutations make one representative per law sufficient.
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Bits{U a=0,b=0;void add(int i){if(i<64)a|=U(1)<<i;else b|=U(1)<<(i-64);}
 int size()const{return __builtin_popcountll(a)+__builtin_popcountll(b);}
 Bits operator&(Bits z)const{return {a&z.a,b&z.b};}};
using V=array<int,5>;
struct T{bool ok;U cuts;};
const int Q=5,g=11,k=4;
vector<int> masks;
Bits compat[6][126],all;
struct Law{array<int,3> ids;array<int,4> mom;};
map<array<int,3>,vector<Law>> laws;
void init(){
 for(int i=0;i<512;i++)if(__builtin_popcount(i)==4)masks.push_back(i);
 for(int i=0;i<126;i++){all.add(i);for(int j=0;j<126;j++){
  int d=4-__builtin_popcount(masks[i]&masks[j]);
  for(int q=1;q<=5;q++)if(q-1<=d&&d<=q)compat[q][i].add(j);
 }}
 for(int q=1;q<=5;q++)for(int s=1;s<=5;s++)for(int r=1;r<=5;r++){
  set<array<int,4>> seen;
  for(int j=0;j<126;j++)for(int h=0;h<126;h++){
   int a=__builtin_popcount(masks[0]&masks[j]),b=__builtin_popcount(masks[0]&masks[h]),
       c=__builtin_popcount(masks[j]&masks[h]),t=__builtin_popcount(masks[0]&masks[j]&masks[h]);
   if(a<4-q||a>5-q||b<4-s||b>5-s||c<4-r||c>5-r)continue;
   array<int,4> m{a,b,c,t};
   if(seen.insert(m).second)laws[{q,s,r}].push_back({{0,j,h},m});
  }
 }
}
int powq(int m){int x=1;while(m--)x*=Q;return x;}
bool valid(V p,int m,int G){
 int e=0,o=999;
 for(int i=0;i<m;i++){
  int a=2*p[i],b=G-a;if(a<1||b<1)return false;
  int E=min(e+a,o+b),O=min(o+a,e+b);e=E;o=O;
 }
 return o>=G;
}
vector<T> table(vector<int> cyc,int n){
 int m=cyc.size();
 vector<T> t(powq(m));
 for(int h=0;h<(int)t.size();h++){
  int x=h;V p{};for(int i=0;i<m;i++){p[i]=1+x%Q;x/=Q;}
  bool ok=valid(p,m,g); U mask=0;
  if(ok)for(int c=0;c<(1<<(n+1));c++){
   V s=p;for(int i=0;i<m;i++)s[i]-=((2*c>>cyc[i])^(2*c>>cyc[(i+1)%m]))&1;
   if(valid(s,m,g-2))mask|=U(1)<<c;
  }
  t[h]={ok,mask};
 }
 return t;
}
struct Star{int id;U up,dn;V pre,suf;};
vector<pair<int,int>> edges(int n){
 vector<pair<int,int>> E;
 for(int i=0;i<n;i++)E.push_back({i,(i+1)%n});
 for(int j:{n,n+1})for(int i=0;i<n;i++)E.push_back({j,i});
 return E;
}
set<string> library(int n){
 auto E=edges(n);int ei[7][7];for(auto &a:ei)fill(a,a+7,-1);
 for(int j=0;j<(int)E.size();j++){auto [a,b]=E[j];ei[a][b]=ei[b][a]=j;}
 vector<int>P(n+2);iota(P.begin(),P.end(),0);vector<vector<int>> aut;
 do{vector<int> v;for(auto [a,b]:E)v.push_back(ei[P[a]][P[b]]);
    if(*min_element(v.begin(),v.end())>=0)aut.push_back(v);
 }while(next_permutation(P.begin(),P.end()));
 vector<vector<T>> A,B,D;vector<pair<int,int>> diag;
 P.resize(n);iota(P.begin(),P.end(),0);auto R=table(P,n);
 for(int i=0;i<n;i++){
  A.push_back(table({i,(i+1)%n,n},n));B.push_back(table({i,(i+1)%n,n+1},n));
  for(int j=i+2;j<n;j++)if(!(i==0&&j==n-1)){
   diag.push_back({i,j});D.push_back(table({i,n,j,n+1},n));
  }
 }
 vector<V> words(R.size());
 for(int id=0;id<(int)words.size();id++){int x=id;
  for(int i=0;i<n;i++){words[id][i]=1+x%Q;x/=Q;}}
 set<string> irr;
 for(int id=0;id<(int)words.size();id++){
  const V&r=words[id];if(!R[id].ok)continue;bool canon=true;
  for(int t=0;t<n;t++)for(int d:{1,-1}){
   V v=r;for(int i=0;i<n;i++)v[i]=r[(t+d*i+2*n)%n];if(v<r)canon=false;
  }
  if(!canon)continue;
  vector<Star> stars;
  for(int j=0;j<(int)words.size();j++){
   const V&s=words[j];Star w{};w.id=j;w.up=w.dn=R[id].cuts;bool ok=true;
   for(int i=0;i<n;i++){
    int h=r[i]-1+Q*((s[(i+1)%n]-1)+Q*(s[i]-1));
    if(!A[i][h].ok){ok=false;break;}
    w.up&=A[i][h].cuts;w.dn&=B[i][h].cuts;
   }
   if(!ok)continue;
   for(int l=0;l<(int)diag.size();l++){
    auto [u,v]=diag[l];w.pre[l]=s[u]-1+Q*(s[v]-1);
    w.suf[l]=Q*Q*((s[v]-1)+Q*(s[u]-1));
   }
   stars.push_back(w);
  }
  for(int i=0;i<(int)stars.size();i++)for(int j=i;j<(int)stars.size();j++){
   const auto &a=stars[i],&b=stars[j];U cuts=a.up&b.dn;bool ok=true;
   for(int l=0;l<(int)diag.size();l++){
    const auto &e=D[l][a.pre[l]+b.suf[l]];
    if(!e.ok){ok=false;break;}cuts&=e.cuts;
   }
   if(ok&&!cuts){
    string s;for(auto v:{r,words[a.id],words[b.id]})for(int u=0;u<n;u++)s+=char('0'+v[u]);
    string best=s;for(const auto &p:aut){string z;for(int u:p)z+=s[u];best=min(best,z);}
    irr.insert(best);
   }
  }
 }
 return irr;
}
using Dom=array<Bits,7>;
int lab[7][7],ans[7];
bool dfs(int todo,Dom d){
 if(!todo)return true;
 int i=-1,nmin=999;
 for(int m=todo;m;m&=m-1){int v=__builtin_ctz(m);int s=d[v].size();if(s<nmin){i=v;nmin=s;}}
 if(!nmin)return false;
 todo^=1<<i;
 for(int half=0;half<2;half++)for(U bits=half?d[i].b:d[i].a;bits;bits&=bits-1){
  int c=64*half+__builtin_ctzll(bits);Dom a=d;bool ok=true;
  for(int m=todo;m;m&=m-1){int v=__builtin_ctz(m),q=lab[i][v];
   if(q){a[v]=a[v]&compat[q][c];if(!(a[v].a|a[v].b)){ok=false;break;}}}
  if(ok){ans[i]=c;if(dfs(todo,a))return true;}
 }
 return false;
}
int main(){
 init();
 for(int n:{4,5}){
  auto lib=library(n);auto E=edges(n);long long tries=0,passed=0;
  for(auto &s:lib){
   for(auto &r:lab)fill(r,r+7,0);
   for(int j=0;j<(int)E.size();j++){auto [a,b]=E[j];lab[a][b]=lab[b][a]=s[j]-'0';}
   for(int h:{n,n+1})for(int i=0;i<n;i++){
    array<int,3> f{h,i,(i+1)%n};
    auto &L=laws[{lab[f[0]][f[1]],lab[f[0]][f[2]],lab[f[1]][f[2]]}];
    assert(!L.empty());
    for(const Law &l:L){
     tries++;Dom d;d.fill(all);int todo=(1<<(n+2))-1;
     for(int j=0;j<3;j++){int u=f[j],c=l.ids[j];ans[u]=c;todo&=~(1<<u);
      for(int v=0;v<n+2;v++)if(lab[u][v])d[v]=d[v]&compat[lab[u][v]][c];}
     if(dfs(todo,d)){
      for(auto [u,v]:E){int q=lab[u][v],delta=k-__builtin_popcount(masks[ans[u]]&masks[ans[v]]);
       assert(q-1<=delta&&delta<=q);}
      for(int j=0;j<3;j++)assert(ans[f[j]]==l.ids[j]);
      passed++;
     }else{
      cout<<"F "<<n<<" "<<s<<" "<<h<<" "<<i;for(int x:l.mom)cout<<" "<<x;cout<<"\n";
     }
    }
   }
  }
  cout<<"S "<<n<<" profiles "<<lib.size()<<" law instances "<<tries<<" exact unscaled extensions "<<passed<<"\n";
 }
}
'''
with tempfile.TemporaryDirectory() as td:
    f=Path(td)/"test.cpp";f.write_text(src);exe=str(Path(td)/"test")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    lines=subprocess.check_output([exe],text=True,timeout=220).splitlines()
bad=[]
for line in lines:
    p=line.split()
    if p[0]=="S":print(line,flush=True)
    else:bad.append((int(p[1]),p[2],*map(int,p[3:])))
print("unscaled misses",len(bad),"distinct profiles",len({(r[0],r[1]) for r in bad}),"examples",bad[:8],flush=True)

# Rescue any unscaled misses with the unrestricted mask LP, accepting only
# integer-checked primal witnesses. A failed precolor extension is not a win.
def mat(n,sub):
    return np.array([[int(m & t == t) for m in range(1<<n)] for u in sub
                     for t in [sum(1<<v for v in u)]],dtype=np.int64)
cache={};hist=Counter();unresolved=[];start=time.monotonic();done=0
for n,s,h,i,*law in bad:
    if time.monotonic()-start>85:break
    key=(n,h,i)
    if key not in cache:
        E=[(j,(j+1)%n) for j in range(n)]+[(u,j) for u in (n,n+1) for j in range(n)]
        j=(i+1)%n
        H=mat(n+2,[()]+[(v,) for v in range(n+2)]+[(h,i),(h,j),(i,j),(h,i,j)])
        J=mat(n+2,E);U=np.vstack((J,-J))
        cache[key]=(H,U)
    H,U=cache[key];qs=list(map(int,s))
    d=np.array([min(4,5-q) for q in qs]+[-max(0,4-q) for q in qs])
    b=np.array([9]+[4]*(n+2)+law)
    res=linprog(np.zeros(1<<(n+2)),A_eq=H,b_eq=b,A_ub=U,b_ub=d,bounds=(0,None),method="highs")
    cert=False
    if res.success:
        x=[Fraction(float(x)).limit_denominator(10000) for x in res.x]
        den=lcm(*(q.denominator for q in x));y=np.array([int(a*den) for a in x],dtype=object)
        cert=min(y)>=0 and np.array_equal(H@y,b.astype(object)*den) and np.all(U@y<=d.astype(object)*den)
        if cert:hist[den]+=1
    if not cert:unresolved.append((n,s,h,i,*law))
    done+=1
print("unscaled misses LP-tested",done,"exact rescues by denominator",sorted(hist.items()),
      "unresolved",len(unresolved),"first",unresolved[:12])
```
