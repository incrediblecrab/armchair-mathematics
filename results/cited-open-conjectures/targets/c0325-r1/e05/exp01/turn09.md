```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as ct
import subprocess
import numpy as np
from pysat.solvers import Solver

# Test actual allowable sequences on every monochrome skeleton, then on
# the skeleton plus each possible single foreign wire, including p.
# A negative projection excludes the entire owner option, independently
# of the incidences involving the other foreign wires.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using V=vector<int>;using A=array<int,12>;using U=unsigned long long;
int pc(int m){return __builtin_popcount(m);}int lo(int m){return __builtin_ctz(m);}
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
V canon(int n,const V&e,A c){
 const int pr[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(;;){
  array<vector<long long>,12>s;A o{},d{};
  for(int i=0;i<n;i++){o[i]=i;s[i]={c[i]};}
  for(int m:e){long long v=1;for(int t=m;t;t&=t-1)v*=pr[c[lo(t)]];
   for(int t=m;t;t&=t-1)s[lo(t)].push_back(v);}
  for(int i=0;i<n;i++)sort(s[i].begin()+1,s[i].end());
  sort(o.begin(),o.begin()+n,[&](int i,int j){return s[i]<s[j];});
  int k=0;for(int i=0;i<n;i++){if(i&&s[o[i]]!=s[o[i-1]])k++;d[o[i]]=k;}
  if(k==n-1){V r;for(int m:e){int q=0;for(int t=m;t;t&=t-1)q|=1<<d[lo(t)];r.push_back(q);}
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
extern "C" void generate(const char* path){
 FILE* out=fopen(path,"w");assert(out);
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
     if(!seen.insert(key).second||!S(n+1,key).mel())return;
     fprintf(out,"%d",n);for(int m:key)fprintf(out," %d",m);fprintf(out,"\n");
    };s.go(s.all,v,n,f);
   }
   if(n<9){auto f=[&](const V&v){int g=0;for(int m:v)if(pc(m)==2)g|=m;
    for(int i=0;i<n;i++)if(s.h[i]+((g>>i)&1)<(int)v.size())return;
    next.insert(canon(n+1,s.ext(v),A{}));};
    s.go(s.all,v,1+*min_element(s.h.begin(),s.h.begin()+n),f);}
  }level.swap(next);
 }fclose(out);
}
bool parity(const S&s){
 using W=array<U,3>;array<W,192> basis{};int ix[12][12][12]={},v=0;
 for(int i=0;i<s.n;i++)for(int j=i+1;j<s.n;j++)for(int k=j+1;k<s.n;k++)ix[i][j][k]=++v;
 auto flip=[&](W&w,int i,int j,int k){
  w[0]^=(i>k)^(j>k);
  if(j>k)swap(j,k);if(i>j)swap(i,j);
  int b=ix[i][j][k];w[b/64]^=1ULL<<(b%64);
 };
 for(int m:s.e){
  V a;for(int u=m;u;u&=u-1)a.push_back(lo(u));
  int ext=s.all^m;if(pc(ext)<2)continue;
  int ref=lo(ext);
  for(int j=1;j<(int)a.size();j++)for(int i=0;i<j;i++)if(i||j>1)
   for(int u=ext&(ext-1);u;u&=u-1){
    int q=lo(u);W w{};
    for(int t:{ref,q}){flip(w,a[0],a[1],t);flip(w,a[i],a[j],t);}
    for(int h=2;h>=0;h--)while(w[h]){
     int b=64*h+63-__builtin_clzll(w[h]);if(!b)return false;
     if(!basis[b][h]){basis[b]=w;goto inserted;}
     for(int z=0;z<=h;z++)w[z]^=basis[b][z];
    }
    inserted:;
   }
 }return true;
}
struct Sweep{
 vector<V> stages;int m,first,vis=0,limit;
 unordered_set<U> dead;
 Sweep(const S&s,int lim):limit(lim){
  int L=*max_element(s.l.begin(),s.l.end(),[](int a,int b){return pc(a)<pc(b);});
  int fin=s.all^L;m=pc(fin);A id{};int k=0;
  for(int t=fin;t;t&=t-1)id[lo(t)]=k++;
  map<int,V> grouped;
  for(int h:s.l)if(pc(h&fin)>=2){
   int b=0;for(int t=h&fin;t;t&=t-1)b|=1<<id[lo(t)];
   if(h&L)grouped[lo(h&L)].push_back(b);else stages.push_back({b});
  }
  for(auto&kv:grouped)stages.push_back(kv.second);
  auto score=[](const V&v){int a=0;for(int b:v)a+=pc(b)*(pc(b)-1);return a;};
  sort(stages.begin(),stages.end(),[&](const V&a,const V&b){return score(a)>score(b);});
  assert(stages.size()<64);
 }
 bool move_stage(A&v,int t){
  for(int b:stages[t]){
   int l=0;while(!(b>>v[l]&1))l++;
   int len=pc(b);
   if(l+len>m)return false;
   for(int j=l+1;j<l+len;j++)if(!(b>>v[j]&1))return false;
   reverse(v.begin()+l,v.begin()+l+len);
  }return true;
 }
 int dfs(A v,U todo){
  if(!todo)return 1;
  if(++vis>limit)return -1;
  if(!dead.insert(todo).second)return 0;
  // For a fixed starting permutation, the completed stages determine every
  // pair orientation, hence the current permutation. No hash of v is needed.
  for(U t=todo;t;t&=t-1){
   int j=__builtin_ctzll(t);A w=v;
   if(move_stage(w,j)){int r=dfs(w,todo^(1ULL<<j));if(r)return r;}
  }return 0;
 }
 int run(){
  if(stages.empty())return 1;
  A v{};for(int i=0;i<m;i++)v[i]=i;
  do{
   if(v[0]>v[m-1])continue;
   A w=v;if(!move_stage(w,0))continue;
   dead.clear();
   int r=dfs(w,((1ULL<<stages.size())-1)^1);
   if(r)return r;
  }while(next_permutation(v.begin(),v.begin()+m));
  return 0;
 }
};
extern "C" int check(int n,const int* e,int ne,int lim){
 S s(n,V(e,e+ne));
 if(!parity(s))return 0;
 if(!s.mel())return 1;
 int r=Sweep(s,lim).run();
 return r<0?4:(r?3:2); // 0,1,2 = rigorous rejections; 4 = UNKNOWN
}
'''
start=monotonic()
tmp=TemporaryDirectory()
p=Path(tmp.name)
(p/"a.cpp").write_text(src)
subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared","a.cpp","-o","a.so"],cwd=p,check=True)
lib=ct.CDLL(str(p/"a.so"))
lib.generate.argtypes=[ct.c_char_p]
lib.generate(str(p/"records").encode())
lib.check.argtypes=[ct.c_int,ct.POINTER(ct.c_int),ct.c_int,ct.c_int]
@lru_cache(None)
def check(n,e):
    return lib.check(n,(ct.c_int*len(e))(*e),len(e),25000)

sets={8:defaultdict(list),9:defaultdict(list)}
points={}
for rec in (p/"records").read_text().splitlines():
    n,*E=map(int,rec.split());E=tuple(E)
    lines=list(E)
    for i,j in combinations(range(n+1),2):
        u=(1<<i)|(1<<j)
        if not any((m&u)==u for m in E):lines.append(u)
    P=tuple(m^(1<<n) for m in lines if m>>n)
    F=tuple(m for m in lines if not m>>n)
    sizes=lambda xs:tuple(sorted((m.bit_count() for m in xs),reverse=True))
    cap=tuple(17-n-sum(m>>i&1 for m in F) for i in range(n))
    sets[n][sizes(P),sizes(F)].append((E,tuple(sorted(cap,reverse=True))))
    points[n,E]=(P,F,cap)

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
            jobs.extend((r,b) for b,d in sets[9][Q,G] if fit(F,d))
assert len(jobs)==1042
jobs.sort()
for k,n in enumerate((8,9)):
    print("solo projection statuses",n,sorted(Counter(check(n+1,e) for e in {j[k] for j in jobs}).items()),flush=True)
jobs=[(r,b) for r,b in jobs if check(9,r)>=3 and check(10,b)>=3]
print("pairs not excluded by solo projections",len(jobs),flush=True)

stats=Counter()
@lru_cache(None)
def options(n,e,cap):
    _,F,_=points[n,e]
    opts=[]
    def visit(i,used,ch):
        if i<len(F):
            visit(i+1,used,ch)
            u=F[i]
            if not u&used and (u|used).bit_count()<=cap:
                visit(i+1,used|u,ch+(i,))
        elif ch:
            chosen={F[t] for t in ch}
            rich=tuple(sorted([m for m in e if m not in chosen]+[m|(1<<(n+1)) for m in chosen]))
            code=check(n+2,rich)
            stats[code]+=1
            if code>=3:opts.append((ch,used))
    visit(0,0,())
    return opts

def solve(r,b):
    _,F,rc=points[8,r];_,G,bc=points[9,b]
    cnf=[];top=0
    def var():
        nonlocal top
        top+=1;return top
    def one(ls):
        cnf.append(ls)
        if len(ls)<6:cnf.extend([[-i,-j] for i,j in combinations(ls,2)])
        else:
            prev=None
            for i in ls[:-1]:
                h=var();cnf.append([-i,h])
                if prev:cnf.extend([[-prev,h],[-prev,-i]])
                prev=h
            cnf.append([-prev,-ls[-1]])
    R=[[var() for _ in range(9)] for m in F]
    B=[[var() for _ in range(8)] for m in G]
    for row in R+B:one(row)
    for n,e,cap,owner in [(9,b,rc,B),(8,r,bc,R)]:
        for i,k in enumerate(cap):
            opts=options(n,e,k)
            if not opts:return False
            sel=[var() for _ in opts];one(sel)
            for f in range(len(owner)):
                yes=[s for s,(ch,u) in zip(sel,opts) if f in ch]
                cnf.append([-owner[f][i]]+yes)
                cnf.extend([[-s,owner[f][i]] for s in yes])
    for f,m in enumerate(F):
        for g,h in enumerate(G):
            for i in range(8):
                if m>>i&1:
                    cnf.extend([[-R[f][j],-B[g][i]] for j in range(9) if h>>j&1])
    with Solver(name="cadical195",bootstrap_with=cnf) as s:
        s.conf_budget(12000)
        return s.solve_limited()
answers=Counter();surv=[];unknown=[]
for i,(r,b) in enumerate(jobs):
    if monotonic()-start>263:break
    res=solve(r,b)
    answers[res]+=1
    if res is True:surv.append((r,b))
    if res is None:unknown.append(i)
    if (i+1)%100==0:print("processed",i+1,dict(answers),"projection cache",check.cache_info().currsize,flush=True)
print("single foreign-wire tests (0 parity, 1 Melchior, 2 sweep UNSAT, 3 sweep SAT, 4 UNKNOWN)",dict(stats))
print("pairs with compatible local sweeps: SAT/UNSAT/UNKNOWN",dict(answers),"not attempted",len(jobs)-sum(answers.values()))
print("SAT by largest parallel sizes",sorted(Counter(tuple(max(m.bit_count() for m in points[n,e][0]) for n,e in [(8,r),(9,b)]) for r,b in surv).items()))
if len(surv)<=25:
    for r,b in surv:print("surviving pair",r,b)
tmp.cleanup()
```
