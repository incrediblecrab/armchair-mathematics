```python
from itertools import combinations
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import subprocess
import numpy as np
from scipy.optimize import linprog

def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
def name(s): return ''.join(str(i+1) for i in range(8) if s>>i&1) or "empty"
pt=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(pt,2)]
pairs=list(map(mask,("15","26","37","48")))
quad={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quad|{sum(t) for t in combinations(pt,3) if not any(sub(sum(t),h) for h in quad)})
F=L+H; ix={s:j for j,s in enumerate(F)}
fl=[0]+pt+F+[255]
intervals=[(u,g) for u in fl for g in fl if u!=g and sub(u,g)]
assert len(intervals)==477
def check(b,c):
    h=dict(zip(F,list(b)+list(c))); h.update({q:0 for q in [0]+pt});h[255]=13
    fails=[]; den=1
    for u,g in intervals:
        Q=h[g]-h[u]
        ats=[q for q in pt if (g^u)&q]
        inter=[s for s in fl if s!=u and s!=g and sub(u,s) and sub(s,g)]
        # Free weights are permitted in general. Here minimum flats in every
        # interval partition g\u, with nonnegative demands. Distribute their
        # weights within each atom; only the total on an atom matters.
        sets=[s for s in inter if h[s]>h[u]]
        if not sets:
            assert Q>=0
            continue
        A=np.array([[int(bool(q&s)) for q in ats] for s in sets])
        d=np.array([h[s]-h[u] for s in sets])
        r=linprog(-d,A_ub=A.T,b_ub=np.ones(len(ats)),bounds=(0,None),method="highs")
        assert r.success
        z=[Fraction(float(x)).limit_denominator(10000) for x in r.x]
        assert all(x>=0 for x in z) and all(sum(x for x,s in zip(z,sets) if q&s)<=1 for q in ats)
        demand=sum(x*int(t) for x,t in zip(z,d))
        if demand>Q:
            fails.append((u,g,demand,Q,[(name(s),str(x)) for x,s in zip(z,sets) if x]))
        else:
            y=[Fraction(float(-x)).limit_denominator(10000) for x in r.ineqlin.marginals]
            assert min(y)>=0 and sum(y)<=Q
            y[0]+=Q-sum(y)
            assert all(sum(a for a,q in zip(y,ats) if s&q)>=h[s]-h[u] for s in inter)
            den=max(den,max(a.denominator for a in y))
    return fails,den

# Decode the two first false-positive candidates, and certify every
# interval's status directly rather than guessing which cut they fail.
def c2(t):return t*(t-1)//2
def c3(t):return t*(t-1)*(t-2)//6
def vp(b,c):
    v=2197-sum(t**3 for t in c);p=220-sum(map(c3,c))
    for i,t in zip(L,b):
        hs=[a for f,a in zip(H,c) if sub(i,f)]
        k=len(hs)-1;d=13+k*t-sum(hs)
        v+=k*t**3-3*d*t*t;p+=(1-d)*c2(t)+k*c3(t)
    return v,p
for m,c in [(8,[8,8,0,0,0,0,0,0,0,0,0,8,0,4,8,0,0,0,0,0,5,0,0,0,0,0,8,0,5,0,5,0,0,0,0,0,5,0,0,5,0]),
            (7,[7,7,0,0,0,0,0,0,0,0,0,7,0,0,7,0,0,0,0,0,0,0,0,0,0,0,7,0,0,0,3,0,0,6,0,6,6,6,0,0,0])]:
    b=[m]+[0]*27
    assert len(c)==41
    f,d=check(b,c)
    print("relaxed leaf",m,"V,P",vp(b,c),"nonzero planes",[(name(h),t) for h,t in zip(H,c) if t],
          "failed intervals",[(name(u),name(g)) for u,g,*_ in f],"first dual",f[:1],flush=True)

# Exact saturated-line search. Put s=13-m. On each endpoint of J all
# remaining incident line heights vanish; its plane residuals are exactly
# the off-pencil plane heights. Impose sum c_H^2 <= s^2 separately at
# BOTH endpoints in every numerical bound. Also impose the residual
# square bounds on all six outside points; use safely rounded-down
# residuals when some other line heights have not been fixed yet.
rows=set()
for U in [0]+pt+L:
    for G in H+[255]:
        if not sub(U,G):continue
        S=[s for s in F if s!=U and s!=G and sub(U,s) and sub(s,G)]
        def gen(a,used,x):
            if x and all((s^U)&used for s in S):
                z={};rhs=0
                for s,w in [(s,1) for s in x]+[(U,1-len(x)),(G,-1)]:
                    if s==255:rhs-=13*w
                    elif s in ix:z[ix[s]]=z.get(ix[s],0)+w
                r=tuple(sorted((j,w) for j,w in z.items() if w))
                if r:rows.add((rhs,r))
            for k in range(a,len(S)):
                if not (S[k]^U)&used:gen(k+1,used|(S[k]^U),x+(S[k],))
        gen(0,0,())
cpp=r'''
#include <algorithm>
#include <array>
#include <vector>
#include <map>
#include <chrono>
#include <cstdio>
#include <climits>
using namespace std;
using A=array<int,69>;using Clock=chrono::steady_clock;
struct Row{int cap,n,j[12],w[12];};vector<Row> R0,R;
int l[28],h[41],J,m,s,grp[41],k[28],p0,p1;vector<int> ed[41],inc[28],gr[2];
int C2(int x){return x*(x-1)/2;}int C3(int x){return x*(x-1)*(x-2)/6;}
struct D{int u,v,q[14],f[14],g[28][14];
 D(int a,int b):u(a),v(b){
  for(int x=0;x<=13;x++){
   q[x]=3*u*x*x-v*C2(x);f[x]=v*C3(x)-u*x*x*x;
   for(int j=0;j<28;j++)g[j][x]=u*(-39*x*x-2*k[j]*x*x*x)+v*((12+k[j]*x)*C2(x)-k[j]*C3(x));
  }
 }};vector<D> ds;
bool prop(A&lo,A&hi){
 bool ch;
 do{ch=false;
 for(auto&r:R){
  int slack=r.cap;
  for(int i=0;i<r.n;i++){int j=r.j[i],w=r.w[i];slack-=w*(w>0?lo[j]:hi[j]);}
  if(slack<0)return false;
  for(int i=0;i<r.n;i++){int j=r.j[i],w=r.w[i];
   if(w>0){int t=lo[j]+slack/w;if(t<hi[j]){hi[j]=t;ch=true;}}
   else{int t=hi[j]-slack/(-w);if(t>lo[j]){lo[j]=t;ch=true;}}
  }
 }
 for(int q=1;q<=128;q*=2){
  int Q=13,lb[41]={},rem;
  for(int j=0;j<28;j++)if(l[j]&q)Q-=lo[j];
  if(Q<0)return false;rem=Q*Q;
  for(int f=0;f<41;f++)if(h[f]&q){
   int w=0;for(int j:ed[f])if(l[j]&q)w+=hi[j];
   lb[f]=max(0,lo[28+f]-w);rem-=lb[f]*lb[f];
  }
  if(rem<0)return false;
  for(int f=0;f<41;f++)if(h[f]&q){
   int w=0;for(int j:ed[f])if(l[j]&q)w+=hi[j];
   int t=hi[28+f];while(t>w&&(t-w)*(t-w)>rem+lb[f]*lb[f])t--;
   if(t<hi[28+f]){hi[28+f]=t;ch=true;}
  }
 }
 }while(ch);return true;
}
void compress(A lo,A hi){
 map<vector<pair<int,int>>,int> mp;
 for(auto&r:R){int c=r.cap,worst=0;vector<pair<int,int>> z;
  for(int i=0;i<r.n;i++){int j=r.j[i],w=r.w[i];
   if(lo[j]==hi[j])c-=lo[j]*w;else{z.emplace_back(j,w);worst+=w*(w>0?hi[j]:lo[j]);}}
  if(worst>c){auto it=mp.find(z);if(it==mp.end())mp[z]=c;else it->second=min(c,it->second);}
 }
 R.clear();for(auto&item:mp){Row r{};r.cap=item.second;for(auto [j,w]:item.first){r.j[r.n]=j;r.w[r.n++]=w;}R.push_back(r);}
}
const int neg=-1000000;
bool bound(const A&lo,const A&hi,const D&d){
 int base=2197*d.u-220*d.v,w[41]={},z[41][14];
 for(int j=0;j<28;j++){
  int S=0,T=0,a=d.q[lo[j]];
  for(int f:inc[j]){S+=lo[28+f];T+=hi[28+f];w[f]+=a;}
  int best=neg;
  for(int t=lo[j];t<=hi[j];t++){
   int u=d.q[t]-a,lb=S;
   if(u<0)for(int f:inc[j])lb+=max(0,t-lo[28+f]);
   best=max(best,d.g[j][t]+u*(u<0?lb:min(T,13+k[j]*t)));
  }
  base+=best;
 }
 for(int f=0;f<41;f++){
  int mx=neg;
  for(int t=lo[28+f];t<=hi[28+f];t++)mx=max(mx,z[f][t]=d.f[t]+w[f]*t);
  if(grp[f]<0)base+=mx;
 }
 for(int g=0;g<2;g++){
  int dp[50]={},nx[50];int C=s*s;
  for(int f:gr[g]){
   int a=lo[28+f],b=hi[28+f];
   if(!b)continue;
   if(a==b){base+=z[f][a];C-=a*a;if(C<0)return false;continue;}
   for(int r=0;r<=C;r++){
    int best=neg;
    for(int t=a;t<=b && t*t<=r;t++)best=max(best,dp[r-t*t]+z[f][t]);
    nx[r]=best;
   }
   copy(nx,nx+C+1,dp);
  }
  base+=dp[C];
 }
 return base>=d.u+d.v;
}
long long ns,pr,numer;A ex;Clock::time_point deadline;
int dfs(A lo,A hi){
 if(((++ns)&511)==1&&Clock::now()>deadline)return -1;
 if(!prop(lo,hi)){pr++;return 0;}
 for(auto&d:ds)if(!bound(lo,hi,d)){numer++;return 0;}
 int j=-1,score=-1,cut=0;
 for(int i=0;i<69;i++)if(lo[i]<hi[i]){
  int z,t;
  if(i<28&&hi[i]>=2){z=150+4*hi[i]+k[i];t=max(1,lo[i]);}
  else if(i>=28){int w=0;for(int a:ed[i-28])w+=lo[a]*lo[a];
   z=50+int(ed[i-28].size())+min(25,w)+2*(hi[i]-lo[i]);t=(lo[i]+hi[i])/2;}
  else{z=20;t=0;}
  if(z>score){j=i;score=z;cut=t;}
 }
 if(j<0){ex=lo;return 1;}
 A h=hi;h[j]=cut;int ret=dfs(lo,h);if(ret)return ret;lo[j]=cut+1;return dfs(lo,hi);
}
int main(){
 int n;if(scanf("%d",&n)!=1)return 2;
 for(int&i:l)if(scanf("%d",&i)!=1)return 2;
 for(int&i:h)if(scanf("%d",&i)!=1)return 2;
 for(int j=0;j<28;j++)for(int f=0;f<41;f++)if((l[j]&h[f])==l[j]){ed[f].push_back(j);inc[j].push_back(f);}
 for(int j=0;j<28;j++)k[j]=int(inc[j].size())-1;
 R0.resize(n);for(auto&r:R0){if(scanf("%d%d",&r.cap,&r.n)!=2||r.n>12)return 2;
  for(int i=0;i<r.n;i++)if(scanf("%d%d",r.j+i,r.w+i)!=2)return 2;}
 for(auto [u,v]:vector<pair<int,int>>{{0,1},{1,12},{1,10},{1,15},{1,8},{1,18},{1,24},{1,7},{1,0}})
  ds.emplace_back(u,v);
 int sec;while(scanf("%d%d%d",&m,&J,&sec)==3){
  s=13-m;A lo{},hi{};hi.fill(s);lo[J]=hi[J]=m;
  for(int f:inc[J]){lo[28+f]=hi[28+f]=m;for(int i:ed[f])if(i!=J)hi[i]=0;}
  p0=l[J]&-l[J];p1=l[J]^p0;gr[0].clear();gr[1].clear();
  for(int f=0;f<41;f++){int b=h[f]&l[J];grp[f]=b==p0?0:b==p1?1:-1;if(grp[f]>=0)gr[grp[f]].push_back(f);}
  R=R0;if(!prop(lo,hi))return 3;compress(lo,hi);ns=pr=numer=0;
  deadline=Clock::now()+chrono::seconds(sec);int st=dfs(lo,hi);
  printf("%d %lld %lld %lld",st,ns,pr,numer);if(st==1)for(int a:ex)printf(" %d",a);puts("");fflush(stdout);
 }
}
'''
with TemporaryDirectory() as td:
    path=Path(td);(path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    data=[str(len(rows))," ".join(map(str,L))," ".join(map(str,H))]
    for k,r in sorted(rows):
        data.append(" ".join(map(str,[k,len(r),*(x for a in r for x in a)])))
    shared="\n".join(data)+"\n"
    for m in (8,7):
        for J in ("12","13","24","15","26"):
            z=subprocess.run([str(path/"s")],input=shared+f"{m} {ix[mask(J)]} 21\n",capture_output=True,text=True,check=True)
            st,n,a,b,*x=map(int,z.stdout.split())
            print("m,J",m,J,"status,nodes,square/pack,numerical",st,n,a,b,flush=True)
            if st==1:
                fail,den=check(x[:28],x[28:])
                print("V,P",vp(x[:28],x[28:]),"failed intervals",len(fail),"first exact rejection",fail[:1],
                      "nonzero heights",[(name(s),t) for s,t in zip(F,x) if t],flush=True)
```
