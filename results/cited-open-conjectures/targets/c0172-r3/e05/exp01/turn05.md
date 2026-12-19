```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Group the three cells around each even-parity cube vertex into one patch.
# Local cell j has cyclic corners (hub, M_j, U_j, M_{j+1}), j modulo 3.
# The four patches have disjoint cell sets. A patch may adapt the hub color
# to its own filling triple without changing any of its six interface colors.
spec = [(61,2),(765,4),(1005,1),(15101,2),(26605,4),(68470315245,1)]
def canon(p):
    d={}
    return tuple(d.setdefault(c,len(d)) for c in p)
pat=sorted(set(map(canon, product(range(4),repeat=4))))
def records(g,s,hole=False):
    n=next(n for n in range(4,12) if g < 1<<(n*(n-1)//2))
    order=[(s+i)%4 for i in range(4)]+list(range(4,n))
    adj=[[] for _ in range(n)]
    for j in range(1,n):
        for i in range(j):
            if (g>>(j*(j-1)//2+i))&1:
                a,b=order.index(i),order.index(j)
                adj[a].append(b); adj[b].append(a)
    out={}
    for p in pat:
        r=set()
        for z in product(range(4),repeat=n-4):
            a=p+z
            masks=[sum(1<<c for c in {a[k] for k in ns}) for ns in adj]
            if all(m.bit_count()>=3 for m in masks[4:]):
                r.add(tuple(m if m.bit_count()<3 else 15 for m in masks[:4]))
        out[p]=r
    return out

R=[records(g,s) for g,k in spec for s in range(k)]+[records(45,0)]
assert len(R)==15 and all(len(r)==1 for r in R[-1].values())
src=r'''
#include <bits/stdc++.h>
using namespace std;
using B=bitset<2744>;
struct Rec{int h,m,u,k;};
vector<Rec> tab[256][15];
int pc(int x){return __builtin_popcount(x);}
int idx(int h,int m,int u,int k){return ((h*4+m)*4+u)*4+k;}
int main(){
 int i,t,a,b,c,d;
 while(cin>>i>>t>>a>>b>>c>>d)tab[i][t].push_back({a,b,c,d});
 for(int hole:{0,1}){
  int total=hole?196:2744, univ[64]={},best[64]={},hist[16]={};
  string bestp[64];
  map<int,int> misses;
  vector<B> feasible;
  vector<string> names;
  for(int word=0;word<4096;word++){
   int u[3],m[3],mx=-1;
   bool can=true;string name;
   for(int j=0;j<6;j++){
    int c=word>>(2*(5-j))&3;
    if(c>mx+1)can=false;mx=max(mx,c);name+=char(48+c);
    (j%2?u:m)[j/2]=c;
   }
   if(!can)continue;
   B cover[64];
   for(int h=0;h<4;h++){
    int I[3];
    for(int j=0;j<3;j++)I[j]=idx(h,m[j],u[j],m[(j+1)%3]);
    for(int x=0;x<(hole?1:14);x++)for(int y=0;y<14;y++)for(int z=0;z<14;z++){
     int id=(x*14+y)*14+z;
     for(auto a:tab[I[0]][hole?14:x])for(auto b:tab[I[1]][y])for(auto c:tab[I[2]][z]){
      if(pc(a.h|b.h|c.h)<3)continue;
      int ok=(pc(a.m|c.k)>=3) | ((pc(a.u)>=3)<<1)
       | ((pc(b.m|a.k)>=3)<<2) | ((pc(b.u)>=3)<<3)
       | ((pc(c.m|b.k)>=3)<<4) | ((pc(c.u)>=3)<<5);
      cover[ok].set(id);
     }
    }
   }
   for(int j=0;j<6;j++)for(int k=0;k<64;k++)if(!(k>>j&1))cover[k]|=cover[k|1<<j];
   feasible.push_back(cover[0]);names.push_back(name);
   for(int k=0;k<64;k++){
    int count=cover[k].count();univ[k]+=(count==total);
    if(count>best[k])best[k]=count,bestp[k]=name;
   }
   misses[total-cover[0].count()]++;
   if(cover[0].count()==total)cout<<"universal feasibility hole="<<hole<<" boundary "<<name<<"\n";
  }
  cout<<"hole="<<hole<<" histogram of #unsupported triples (hub required, boundary free):";
  for(auto [k,v]:misses)cout<<" "<<k<<":"<<v;cout<<"\n";
  for(int k:{0,1,2,3,5,7,10,21,42,63})
   cout<<"obligations "<<k<<" universal "<<univ[k]<<" best "<<best[k]<<"/"<<total<<" at "<<bestp[k]<<"\n";
  // Exact inclusion-minimal feasible boundary-pattern sets of filling triples.
  vector<bitset<256>> minimal;
  for(int id=0;id<total;id++){
   bitset<256> x;
   for(unsigned p=0;p<feasible.size();p++)if(feasible[p][id])x.set(p);
   bool dom=false;for(auto y:minimal)if((x&y)==y){dom=true;break;}
   if(dom)continue;
   minimal.erase(remove_if(minimal.begin(),minimal.end(),[&](auto y){return (x&y)==x;}),minimal.end());
   minimal.push_back(x);
  }
  cout<<"minimal feasibility sets "<<minimal.size()<<", smallest size "
      <<min_element(minimal.begin(),minimal.end(),[](auto a,auto b){return a.count()<b.count();})->count()<<"\n";
 }
}
'''
with TemporaryDirectory() as tmp:
    w=Path(tmp)
    (w/"trip.cpp").write_text(src)
    subprocess.run(["g++","-O3","-march=native","-std=c++17","trip.cpp","-o","trip"],cwd=w,check=True)
    lines=[]
    for p in product(range(4),repeat=4):
        q=canon(p)
        inv=list(dict.fromkeys(p));inv+=sorted(set(range(4))-set(inv))
        image=[sum(1<<inv[c] for c in range(4) if m>>c&1) for m in range(16)]
        i=sum(c*4**(3-j) for j,c in enumerate(p))
        for t,table in enumerate(R):
            for r in table[q]:
                lines.append(" ".join(map(str,(i,t,*(image[m] for m in r)))))
    subprocess.run(["./trip"],cwd=w,input="\n".join(lines),text=True,check=True)
```
