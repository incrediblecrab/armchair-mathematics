```python
# A determined monochrome realization allows a finite exact search for
# the whole opposite color, without enumerating its abstract covers.
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np

src = r'''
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
    p=Path(d); (p/"g.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","g.cpp","-o","g"],cwd=p,check=True)
    records=subprocess.check_output(["./g"],cwd=p,text=True).splitlines()

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b

def all_lines(n,e):
    return (*e,*(z for i,j in combinations(range(n+1),2)
                 if not any((m&(z:=(1<<i)|(1<<j)))==z for m in e))) if e else tuple(
                     (1<<i)|(1<<j) for i,j in combinations(range(n+1),2))

sets={8:defaultdict(list),9:defaultdict(list)}
for rec in records:
    n,*e=map(int,rec.split());e=tuple(e)
    L=all_lines(n,e)
    P=tuple(sorted((m.bit_count()-1 for m in L if m>>n),reverse=True))
    F=tuple(sorted((m.bit_count() for m in L if not m>>n),reverse=True))
    if P[0]>=(6 if n==8 else 5):continue
    c=tuple(sorted((17-n-sum(m>>i&1 for m in L if not m>>n) for i in range(n)),reverse=True))
    sets[n][P,F].append((e,c))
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
    for z in np.flatnonzero((bt>=bound-vec(8,P,F)).all(axis=1)):
        Q,G=bk[z]
        for r,c in reds:
            if fit(G,c):jobs.extend((r,b) for b,d in sets[9][Q,G] if fit(F,d))
print("skeleton pairs after parallel-class exclusions, before projection tests:",len(jobs),flush=True)

def recipe(n,e):
    N=n+1;full=(1<<N)-1
    thru=[[m for m in e if m>>i&1] for i in range(N)]
    # dp[S] = minimum number of scalar coordinates used in building S.
    dp={}
    for fr in combinations(range(N),4):
        S=sum(1<<i for i in fr)
        if all((S&m).bit_count()<=2 for m in e):dp[S]=(0,fr,())
    for S in range(full):
        if S not in dp:continue
        d,fr,seq=dp[S]
        for i in bits(full^S):
            ls=[tuple(bits(m&S))[:2] for m in thru[i] if (m&S).bit_count()>=2][:2]
            U=S|(1<<i);cost=d+2-len(ls)
            if U not in dp or dp[U][0]>cost:
                dp[U]=(cost,fr,seq+((i,ls),))
    return dp[full]

def cross(a,b):
    v=(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
    g=gcd(*v)
    if not g:return None
    if next(t for t in v if t)<0:g=-g
    return tuple(t//g for t in v)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def rigid_points(n,e,fr,seq):
    ps=[None]*(n+1)
    for i,v in zip(fr,[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]):ps[i]=v
    for i,ls in seq:
        h=[cross(ps[a],ps[b]) for a,b in ls]
        if None in h:return None
        ps[i]=cross(*h)
        if ps[i] is None:return None
    if len(set(ps))!=len(ps):return None
    for i,j,k in combinations(range(n+1),3):
        m=(1<<i)|(1<<j)|(1<<k)
        if (dot(cross(ps[i],ps[j]),ps[k])==0)!=any((m&t)==m for t in e):return None
    return tuple(ps)

def complete(n,e,ps):
    t=17-n
    lines=all_lines(n,e)
    def normal(m):
        i,j,*_=bits(m);return cross(ps[i],ps[j])
    finite=[normal(m) for m in lines if not m>>n]
    banned=[normal(m) for m in lines if m>>n]
    if len(finite)<=t:return "anchor not forced",None,0
    @lru_cache(None)
    def allowed(v):return v is not None and all(dot(v,h) for h in banned)
    @lru_cache(None)
    def own(v):return sum(1<<i for i,h in enumerate(finite) if not dot(h,v))
    anchors={v for a,b in combinations(finite,2) if allowed(v:=cross(a,b))}
    full=(1<<len(finite))-1
    def witness(a,b):
        h=cross(a,b)
        return sum(1<<i for i,s in enumerate(ps) if not dot(h,s))
    for root in sorted(anchors):
        candidates=set()
        for h in finite:
            if not dot(h,root):continue
            for b in ps:
                v=cross(h,cross(b,root))
                if allowed(v):candidates.add(v)
        vs=[root]+sorted(candidates)
        ow=[own(v) for v in vs];rel=[0]*len(vs);wm={}
        for i,j in combinations(range(len(vs)),2):
            w=witness(vs[i],vs[j])
            if w.bit_count()==1 and not (ow[i]&ow[j]):
                rel[i]|=1<<j;rel[j]|=1<<i;wm[i,j]=w
        by=[sum(1<<i for i,m in enumerate(ow) if m>>j&1) for j in range(len(finite))]
        def dfs(ch,can,rem,safehit):
            left=t-len(ch)
            if left==0:
                if rem==0 and (safehit&((1<<n)-1))==(1<<n)-1:return tuple(vs[i] for i in ch)
                return None
            if can.bit_count()<left or rem.bit_count()<left:return None
            cand=min((can&by[j] for j in bits(rem)),key=int.bit_count)
            for i in bits(cand):
                assert rem&ow[i]==ow[i]
                w=safehit
                for j in ch:w|=wm[min(i,j),max(i,j)]
                ans=dfs(ch+(i,),can&rel[i],rem^ow[i],w)
                if ans:return ans
        ans=dfs((0,),rel[0],full^ow[0],0)
        if ans:return "real survivor",ans,len(anchors)
    return "no real completion",None,len(anchors)

statuses={};statuscount=Counter();params=Counter();anchorcount=Counter();sols=[]
for ix,n in enumerate((8,9)):
    for e in sorted({j[ix] for j in jobs}):
        d,fr,seq=recipe(n,e);params[n,d]+=1
        if d:
            st=f"{d} free parameters"
        else:
            ps=rigid_points(n,e,fr,seq)
            if ps is None:st="inconsistent frame closure"
            else:
                st,ans,na=complete(n,e,ps);anchorcount[n]+=na
                if ans:sols.append((n,e,ps,ans))
        statuses[n,e]=st;statuscount[n,st]+=1
print("minimum construction parameters:",sorted(params.items()))
print("rigid realization/completion results:",sorted(statuscount.items()))
print("distinct admissible double-pencil anchors summed over rigid systems:",dict(anchorcount))
dead={"inconsistent frame closure","no real completion"}
remain=[(r,b) for r,b in jobs if statuses[8,r] not in dead and statuses[9,b] not in dead]
print("pairs excluded by exact coordinates:",len(jobs)-len(remain),"not excluded:",len(remain))
print("unexcluded by red/blue status:",sorted(Counter((statuses[8,r],statuses[9,b]) for r,b in remain).items()))
print("exact projective point realizations (base color + p last; opposite color):",sols[:3])
```
