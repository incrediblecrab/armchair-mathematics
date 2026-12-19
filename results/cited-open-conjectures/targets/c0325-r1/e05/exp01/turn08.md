```python
# Full incidence test before assigning sweep orders. Each finite monochrome
# pencil chooses its unique opposite-color owner. A red-blue pair may be
# consumed by at most one pencil, and every wire must own a pencil.
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from hashlib import sha256
import subprocess
import numpy as np
from pysat.solvers import Solver

src = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;using A=array<int,12>;
int pc(int m){return __builtin_popcount(m);}int lo(int m){return __builtin_ctz(m);}
V canon(int n,const V&e,A c){
 const int pr[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(;;){
  array<vector<long long>,12>s;A o{},d{};
  for(int i=0;i<n;i++){o[i]=i;s[i]={c[i]};}
  for(int m:e){long long v=1;for(int u=m;u;u&=u-1)v*=pr[c[lo(u)]];
   for(int u=m;u;u&=u-1)s[lo(u)].push_back(v);}
  for(int i=0;i<n;i++)sort(s[i].begin()+1,s[i].end());
  sort(o.begin(),o.begin()+n,[&](int i,int j){return s[i]<s[j];});
  int k=0;for(int i=0;i<n;i++){if(i&&s[o[i]]!=s[o[i-1]])k++;d[o[i]]=k;}
  if(k==n-1){V r;for(int m:e){int q=0;for(int u=m;u;u&=u-1)q|=1<<d[lo(u)];r.push_back(q);}
   sort(r.begin(),r.end());return r;}
  if(d==c)break;c=d;
 }
 A z{};for(int i=0;i<n;i++)z[c[i]]++;
 int k=-1;for(int i=0;i<n;i++)if(z[i]>1&&(k<0||z[i]<z[k]))k=i;
 V best,tr;bool first=true;
 for(int i=0;i<n;i++)if(c[i]==k){bool skip=false;
  for(int j:tr){bool t=true;int q=(1<<i)|(1<<j);
   for(int m:e)if(pc(m&q)==1&&!binary_search(e.begin(),e.end(),m^q)){t=false;break;}
   if(t){skip=true;break;}}
  if(skip)continue;tr.push_back(i);A d{};
  for(int j=0;j<n;j++)d[j]=c[j]+(c[j]>k||j==i);
  V r=canon(n,e,d);if(first||r<best){best=r;first=false;}
 }return best;
}
struct S{
 int n,all;V e,l;array<V,12> thru;A h{},d{};
 S(int nn,V ee):n(nn),all((1<<n)-1),e(ee),l(e){A a{};
  for(int m:e)for(int u=m;u;u&=u-1){int i=lo(u);a[i]|=m;h[i]++;}
  for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(a[i]>>j&1))l.push_back((1<<i)|(1<<j));
  for(int m:l)for(int u=m;u;u&=u-1){thru[lo(u)].push_back(m);d[lo(u)]++;}
 }
 bool mel(){for(int u=7;u<=all;u++)if(pc(u)>=3){int v=0;
  for(int m:l){if((m&u)==u){v=3;break;}int k=pc(m&u);if(k>=2)v+=3-k;}
  if(v<3)return false;}return true;}
 V ext(const V&v){V r;for(int m:e)if(find(v.begin(),v.end(),m)==v.end())r.push_back(m);
  for(int m:v)r.push_back(m|(1<<n));sort(r.begin(),r.end());return r;}
 template<class F> void go(int u,V&v,int lim,F&f){
  if(!u||(int)v.size()==lim){f(v);return;}go(u&(u-1),v,lim,f);
  for(int m:thru[lo(u)])if((m&u)==m){v.push_back(m);go(u^m,v,lim,f);v.pop_back();}
 }
};
int main(){
 set<V> level{V{}};
 for(int n=2;n<=9;n++){
  set<V> next,seen;
  for(auto&e:level){
   S s(n,e);V v;int b=17-n;
   if(n>=8&&*max_element(s.d.begin(),s.d.begin()+n)<=b-1&&s.mel()){
    int need=0;for(int i=0;i<n;i++)if(s.d[i]>b-2)need|=1<<i;
    auto f=[&](const V&v){int u=0;for(int m:v)u|=m;
     if((need&~u)||(int)(s.l.size()-v.size())<b)return;
     A c{};c[n]=1;V key=canon(n+1,s.ext(v),c);
     if(!seen.insert(key).second)return;
     if(!S(n+1,key).mel())return;
     cout<<n;for(int m:key)cout<<" "<<m;cout<<"\n";
    };s.go(s.all,v,n,f);
   }
   if(n<9){auto f=[&](const V&v){int g=0;for(int m:v)if(pc(m)==2)g|=m;
    for(int i=0;i<n;i++)if(s.h[i]+((g>>i)&1)<(int)v.size())return;
    next.insert(canon(n+1,s.ext(v),A{}));};
    s.go(s.all,v,1+*min_element(s.h.begin(),s.h.begin()+n),f);}
  }level.swap(next);
 }
}
'''
start=monotonic()
with TemporaryDirectory() as d:
    p=Path(d)
    (p/"g.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","g.cpp","-o","g"],cwd=p,check=True)
    records=subprocess.check_output(["./g"],cwd=p,text=True).splitlines()

sets={8:defaultdict(list),9:defaultdict(list)}
points={8:{},9:{}}
for rec in records:
    n,*E=map(int,rec.split())
    E=tuple(E)
    lines=list(E)
    for i,j in combinations(range(n+1),2):
        u=(1<<i)|(1<<j)
        if not any((m&u)==u for m in E):lines.append(u)
    P=tuple(m^(1<<n) for m in lines if m>>n)
    F=tuple(m for m in lines if not m>>n)
    sizes=lambda xs:tuple(sorted((m.bit_count() for m in xs),reverse=True))
    cap=tuple(sorted((17-n-sum(m>>i&1 for m in F) for i in range(n)),reverse=True))
    sets[n][sizes(P),sizes(F)].append((E,cap))
    points[n][E]=(P,F)
del records
def C(n,k):return comb(n,k) if 0<=k<=n else 0
tests=[(i,j,p) for i in range(1,9) for j in range(1,10) for p in (0,1) if p or min(i,j)>=2]
@lru_cache(None)
def mu(r,s,e):
    return np.array([sum(C(r,u)*C(8-r,i-u)*C(s,v)*C(9-s,j-v)*
                         (3-u-v-p*e if u+v+p*e>=2 else 0)
                         for u in range(min(r,i)+1) for v in range(min(s,j)+1))
                     for i,j,p in tests],dtype=np.int64)
def vec(n,P,F):
    f=lambda k,l,e:mu(k,l,e) if n==8 else mu(l,k,e)
    return sum(f(k,0,1) for k in P)+sum(f(k,1,0)-k*f(1,1,0) for k in F)
@lru_cache(None)
def fit(items,caps):
    @lru_cache(None)
    def visit(i,bins):
        if len(items)-i<sum(not used for c,used in bins):return False
        if i==len(items):return True
        for j,(c,y) in enumerate(bins):
            if c<items[i] or (j and bins[j-1]==bins[j]):continue
            u=list(bins);u[j]=(c-items[i],True)
            if visit(i+1,tuple(sorted(u))):return True
        return False
    return sum(items)<=sum(caps) and visit(0,tuple(sorted((c,False) for c in caps)))
bk=list(sets[9])
bt=np.array([vec(9,*k) for k in bk])
bound=np.array([3*C(8,i)*C(9,j) for i,j,p in tests])-72*mu(1,1,0)
jobs=[]
for (P,F),reds in sets[8].items():
    if P[0]==6:continue
    for z in np.flatnonzero((bt>=bound-vec(8,P,F)).all(axis=1)):
        Q,G=bk[z]
        for r,c in reds:
            if not fit(G,c):continue
            for b,d in sets[9][Q,G]:
                if fit(F,d):jobs.append((r,b))
jobs.sort()
print("after removing six-red-parallel branch:",len(jobs),flush=True)

# Extra necessary pruning: along a wire each foreign pencil that it owns
# uses all its member wires; each of the wire's own finite pencils needs
# a distinct foreign wire not already used up there.
@lru_cache(None)
def local_choices(n,cap,pencils):
    opts=[]
    def visit(i,used,chosen):
        if i==len(pencils):
            if chosen:opts.append((chosen,used))
            return
        visit(i+1,used,chosen)
        u=pencils[i]
        if not used&u and (u|used).bit_count()<=cap:
            visit(i+1,u|used,chosen|(1<<i))
    visit(0,0,0)
    return tuple(opts)

def instance(r,b):
    P,F=points[8][r];Q,G=points[9][b]
    # One row-option variable represents the *entire* set of pencils owned
    # by that wire. Requiring a unique row-option avoids undercounting the
    # remaining free cells; other-wire options are linked through pencil ids.
    top=0; cnf=[]
    def var():
        nonlocal top
        top+=1;return top
    def one(ls):
        if not ls:
            cnf.append([]);return
        cnf.append(ls)
        if len(ls)<6:
            cnf.extend([[-x,-y] for x,y in combinations(ls,2)])
        else:
            prev=None
            for x in ls[:-1]:
                new=var();cnf.append([-x,new])
                if prev:
                    cnf.extend([[-prev,new],[-prev,-x]])
                prev=new
            cnf.append([-prev,-ls[-1]])
    R=[[var() for j in range(9)] for m in F]
    B=[[var() for i in range(8)] for m in G]
    for z in R+B:one(z)
    for n,own,other,owner,opposite in [(8,F,G,B,R),(9,G,F,R,B)]:
        for i in range(n):
            incident=[f for f,m in enumerate(own) if m>>i&1]
            cap=17-n-len(incident)
            options=local_choices(n,cap,other)
            if not options:return None
            # For larger domains use the equivalent clauses directly,
            # with no redundant row-selector variables.
            if len(options)<=70:
                sel=[var() for _ in options];one(sel)
                for f in range(len(other)):
                    cnf.append([-owner[f][i]]+
                               [s for s,(choice,used) in zip(sel,options) if choice>>f&1])
                    cnf.extend([[-s,owner[f][i]] for s,(choice,used) in zip(sel,options)
                                if choice>>f&1])
            else:
                cnf.append([row[i] for row in owner])
            for j in range(17-n):
                taking=[owner[f][i] for f,m in enumerate(other) if m>>j&1]
                for x,y in combinations(taking,2):cnf.append([-x,-y])
                if n==8:
                    for x in taking:
                        for f in incident:cnf.append([-x,-opposite[f][j]])
    return cnf,R,B

def check_model(r,b,R,B,model):
    pos={x for x in model if x>0}
    p=17
    P,F=points[8][r];Q,G=points[9][b]
    lines=[m|1<<p for m in P]+[(m<<8)|1<<p for m in Q]
    unsafe=0
    for n,ms,rows in [(8,F,R),(9,G,B)]:
        for m,row in zip(ms,rows):
            j,=[i for i,x in enumerate(row) if x in pos]
            h=1<<(j+(8 if n==8 else 0))
            unsafe|=h;lines.append((m if n==8 else m<<8)|h)
    assert unsafe==(1<<17)-1
    assert all((u&v).bit_count()<=1 for u,v in combinations(lines,2))
    for i,j in combinations(range(18),2):
        u=(1<<i)|(1<<j)
        if not any((m&u)==u for m in lines):
            assert i<8<=j<17
            lines.append(u)
    return tuple(sorted(lines))

end=start+265
status=Counter(); rich=Counter(); examples={}; hard=[]
for ix,(r,b) in enumerate(jobs):
    if monotonic()>end:break
    inst=instance(r,b)
    if inst is None:ans=False
    else:
        cnf,R,B=inst
        with Solver(name="cadical195",bootstrap_with=cnf) as s:
            s.conf_budget(3000)
            ans=s.solve_limited()
            if ans is True:
                lines=check_model(r,b,R,B,s.get_model())
                key=tuple(max(m.bit_count() for m in sum(points[n][k],())) for n,k in [(8,r),(9,b)])
                rich[key]+=1
                examples.setdefault(key,(r,b,lines))
    status[ans]+=1
    if ans is None:hard.append(ix)
    if (ix+1)%200==0:print("processed",ix+1,dict(status),flush=True)
print("abstract cover SAT/UNSAT/UNKNOWN",dict(status),"unattempted",len(jobs)-sum(status.values()))
print("SAT by largest monochrome pencil, including finite pencils:",sorted(rich.items()))
print("unknown job ids",hard[:35],"digest",sha256(repr(hard).encode()).hexdigest()[:16])
if examples:
    key=min(examples)
    print("first cover in smallest richness class",key,examples[key],
          "(bits 0..7 red, 8..16 blue, 17 singleton; not a wiring certificate)")
```
