```python
# Test full 18-point determinant signs, not just signs on projections.
# A contradiction yields four-bracket equations whose XOR is literally 0=1.
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, base64, zlib, hashlib
import numpy as np
from pysat.solvers import Solver

gen=r'''
#include <algorithm>
#include <array>
#include <cstdio>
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
     if(!seen.insert(key).second||!S(n+1,key).mel())return;
     printf("%d",n);for(int m:key)printf(" %d",m);puts("");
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
with TemporaryDirectory() as d:
    p=Path(d);(p/"g.cpp").write_text(gen)
    subprocess.run(["c++","-O3","-std=c++17","g.cpp","-o","g"],cwd=p,check=True)
    records=subprocess.check_output(["./g"],cwd=p,text=True).splitlines()

def bits(s):
    while s:
        b=s&-s;yield b.bit_length()-1;s^=b

@lru_cache(None)
def system(n,e):
    ls=list(e)
    for i,j in combinations(range(n+1),2):
        u=(1<<i)|(1<<j)
        if not any((m&u)==u for m in e):ls.append(u)
    return tuple(m^(1<<n) for m in ls if m>>n),tuple(m for m in ls if not m>>n)

def sizes(z):return tuple(sorted((m.bit_count() for m in z),reverse=True))
objs={8:defaultdict(list),9:defaultdict(list)}
for rec in records:
    n,*e=map(int,rec.split());e=tuple(e)
    p,f=system(n,e);P,F=sizes(p),sizes(f)
    if P[0]>=(6 if n==8 else 5):continue
    c=tuple(sorted((17-n-sum(m>>i&1 for m in f) for i in range(n)),reverse=True))
    objs[n][P,F].append((e,c))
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
bk=list(objs[9]);bt=np.array([vec(9,*k) for k in bk])
bound=np.array([3*C(8,i)*C(9,j) for i,j,p in tests])-72*mu(1,1,0)
jobs=[]
for (P,F),rs in objs[8].items():
    for z in np.flatnonzero((bt>=bound-vec(8,P,F)).all(axis=1)):
        Q,G=bk[z]
        for r,c in rs:
            if fit(G,c):jobs.extend((r,b) for b,d in objs[9][Q,G] if fit(F,d))
jobs.sort()
assert len(jobs)==994

# For later independent replay, index marked skeletons by their lexicographic
# rank in the *unfiltered* generator output for that size.
catalog={n:sorted(tuple(map(int,s.split()[1:])) for s in records if s.startswith(str(n)+" ")) for n in (8,9)}
same={}
for n in (8,9):
    same[n]={s:i for i,s in enumerate(catalog[n])}

@lru_cache(None)
def local(ms,cap):
    out=[]
    def visit(i,used,ch):
        if i==len(ms):
            if ch:out.append(ch)
            return
        visit(i+1,used,ch)
        m=ms[i]
        if not m&used and (used|m).bit_count()<=cap:
            visit(i+1,used|m,ch|(1<<i))
    visit(0,0,0);return out

def instance(r,b):
    P,F=system(8,r);Q,G=system(9,b)
    cs=[];top=0
    def var():
        nonlocal top
        top+=1;return top
    def one(ls):
        cs.append(ls)
        if len(ls)<6:cs.extend([[-i,-j] for i,j in combinations(ls,2)])
        else:
            prev=None
            for i in ls[:-1]:
                h=var();cs.append([-i,h])
                if prev:cs.extend([[-prev,h],[-prev,-i]])
                prev=h
            cs.append([-prev,-ls[-1]])
    R=[[var() for _ in range(9)] for m in F]
    B=[[var() for _ in range(8)] for m in G]
    for row in R+B:one(row)
    for n,own,other,owner in [(8,F,G,B),(9,G,F,R)]:
        for i in range(n):
            cap=17-n-sum((m>>i)&1 for m in own)
            opts=local(other,cap)
            if not opts:return None
            if len(opts)<=70:
                sel=[var() for _ in opts];one(sel)
                for f,row in enumerate(owner):
                    yes=[s for s,ch in zip(sel,opts) if ch>>f&1]
                    cs.append([-row[i]]+yes);cs.extend([[-s,row[i]] for s in yes])
            else:cs.append([row[i] for row in owner])
            for j in range(17-n):
                taking=[owner[f][i] for f,m in enumerate(other) if m>>j&1]
                cs.extend([[-x,-y] for x,y in combinations(taking,2)])
    for f,m in enumerate(F):
        for g,h in enumerate(G):
            cs.extend([[-R[f][j],-B[g][i]] for i in bits(m) for j in bits(h)])
    fixed=[(1<<17)|m for m in P]+[(1<<17)|(m<<8) for m in Q]
    rows=[[(v,m|(1<<(8+j))) for j,v in enumerate(row)] for m,row in zip(F,R)]
    rows += [[(v,(m<<8)|(1<<i)) for i,v in enumerate(row)] for m,row in zip(G,B)]
    return cs,fixed,rows

tri={abc:1<<(i+1) for i,abc in enumerate(combinations(range(18),3))}
@lru_cache(None)
def term(i,j,z):
    return tri[tuple(sorted((i,j,z)))] ^ ((i>z)^(j>z))
@lru_cache(None)
def eqs(m,universe):
    a=list(bits(m&universe));out=list(bits(universe&~m))
    if len(a)<3 or len(out)<2:return ()
    i,j=a[:2];z=out[0]
    return tuple((term(i,j,z)^term(h,k,z)^term(i,j,w)^term(h,k,w),
                  (i,j,h,k,z,w))
                 for h,k in combinations(a,2) if (h,k)!=(i,j) for w in out[1:])
FULL=(1<<18)-1
def parity(lines,universe=FULL,proof=False):
    base={};rows=[]
    for m in lines:
        for v,desc in eqs(m,universe):
            if proof:
                tag=1<<len(rows);rows.append((v,desc))
            else:tag=0
            while v>1:
                k=v.bit_length()
                if k not in base:
                    base[k]=(v,tag);break
                u,t=base[k];v^=u;tag^=t
            if v==1:
                if not proof:return False
                cert=[rows[t] for t in bits(tag)]
                from functools import reduce
                from operator import xor
                assert reduce(xor,(v for v,_ in cert),0)==1
                return [d for _,d in cert]
    return True

res=Counter();keep=[];parpass=[]
for r,b in jobs:
    inst=instance(r,b)
    if inst is None:res["incidence UNSAT"]+=1;continue
    cs,fixed,rows=inst
    with Solver(name="cadical195",bootstrap_with=cs) as s:
        s.conf_budget(6000);ans=s.solve_limited()
        if ans is False:res["incidence UNSAT"]+=1;continue
        keep.append((r,b))
        if ans is None:res["incidence UNKNOWN"]+=1;continue
        pos=set(s.get_model())
        chosen=[next(m for v,m in row if v in pos) for row in rows]
        ls=fixed+chosen
        assert all((m&h).bit_count()<=1 for m,h in combinations(ls,2))
        if parity(ls):
            parpass.append((same[8][r],same[9][b],sorted(ls)))
            res["first cover parity feasible"]+=1
        else:res["first cover parity contradiction"]+=1
print("994-pair full-cover experiment:",dict(res))
print("first-model parity survivors (not necessarily orientable):",parpass[:2])

sample=(258,269,272,534,544,640,1040,1056,1098,2056,2097,2880,4097,4196,5504,8196,8344,9729,14338,16385,16400,16546,24640,32770,32776,32961,36880,52228,65539,65540,65552,65600,67712,86536,106784,131073,131074,131112,131152,131204,133120,135168,139264,147712,164352,197632)
assert parity(sample) is False
u=FULL
for i in reversed(range(18)):
    if not parity(sample,u^(1<<i)):u^=1<<i
cert=parity(sample,u,True)
print("turn-8 explicit cover: inconsistent restriction",list(bits(u)),
      "four-bracket equations (ij,hk;z,w), XOR=1:",cert)

# Portable self-contained instance: two dictionaries of marked rich-line masks,
# followed by each red dictionary entry's list of compatible blue indices.
# Unsampled alternate covers of SAT pairs remain live.
rd=sorted({r for r,b in keep});bd=sorted({b for r,b in keep})
blob=bytearray()
def put(x):
    while x>=128:blob.append((x&127)|128);x>>=7
    blob.append(x)
for D in (rd,bd):
    put(len(D))
    for e in D:
        put(len(e));last=0
        for m in e:put(m-last);last=m
for r in rd:
    ns=sorted(bd.index(b) for a,b in keep if a==r)
    put(len(ns));last=0
    for j in ns:put(j-last);last=j
pack=base64.b85encode(zlib.compress(blob,9)).decode()
print("portable residual dictionaries/pairs:",len(rd),len(bd),len(keep),
      "raw sha256",hashlib.sha256(blob).hexdigest(),"packed characters",len(pack))
print("DATA",pack)
```
