```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Domain branch-and-bound on the remaining m=6 marked shards. Bounds
# maximize u*V-v*P using integral arithmetic. Unlike an LP feasibility
# tree, neither a floating-point solution nor a rounded dual is needed.
def mask(s): return sum(1 << (int(c)-1) for c in s)
def sub(x,y): return x&y==x
p=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quads={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quads|{sum(t) for t in combinations(p,3) if not any(sub(sum(t),h) for h in quads)})
idx={s:j for j,s in enumerate(L+H)}
rows=set()
def row(terms,r):
    z={}
    for s,w in terms:
        if s==255:r-=13*w
        elif s in idx:z[idx[s]]=z.get(idx[s],0)+w
    rr=tuple(sorted((j,w) for j,w in z.items() if w))
    if rr:rows.add((r,rr))
for U in [0]+p+L:
    for G in H+[255]:
        if not sub(U,G):continue
        S=[s for s in L+H if s!=U and s!=G and sub(U,s) and sub(s,G)]
        def gen(a,used,x):
            if x and all((s^U)&used for s in S):
                row([(s,1) for s in x]+[(U,1-len(x)),(G,-1)],0)
            for k in range(a,len(S)):
                if not (S[k]^U)&used:gen(k+1,used|(S[k]^U),x+(S[k],))
        gen(0,0,())
for q in p:
    for A in combinations([h for h in H if h&q],3):
        cover={s:sum(bool(s&h) for h in A) for s in p if s!=q}
        if max(cover.values())>2 or not all(i&j!=q for i,j in combinations(A,2)):continue
        row([(h,1) for h in A]+[(q|s,2-n) for s,n in cover.items()],26)

cpp=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <vector>
#include <utility>
#include <climits>
using namespace std;
using A=array<int,69>; using Clock=chrono::steady_clock;
struct Row {int k,n,id[12],w[12];}; vector<Row> rows;
vector<int> inc[28],ed[41]; int M=6,lm[28],hm[41];
int c2(int t){return t*(t-1)/2;} int c3(int t){return t*(t-1)*(t-2)/6;}
struct Direction {
 int u,v,g[28][14],q[14],f[14];
 Direction(int U,int V):u(U),v(V){
  for(int t=0;t<=13;t++){q[t]=3*u*t*t-v*c2(t);f[t]=v*c3(t)-u*t*t*t;}
  for(int j=0;j<28;j++)for(int t=0;t<=13;t++){
   int k=inc[j].size()-1;
   g[j][t]=u*(-39*t*t-2*k*t*t*t)+v*((12+k*t)*c2(t)-k*c3(t));
  }
 }
}; vector<Direction> dirs;
bool prop(A& lo,A& hi){
 bool ch;
 do{ch=false;
 for(auto&r:rows){
  int sl=r.k;
  for(int a=0;a<r.n;a++){int j=r.id[a],w=r.w[a];sl-=w*(w>0?lo[j]:hi[j]);}
  if(sl<0)return false;
  for(int a=0;a<r.n;a++){
   int j=r.id[a],w=r.w[a];
   if(w>0){int h=lo[j]+sl/w;if(h<hi[j]){hi[j]=h;ch=true;}}
   else{int l=hi[j]-sl/(-w);if(l>lo[j]){lo[j]=l;ch=true;}}
  }
 }
 }while(ch);return true;
}
long long ns,np,nj,nprice,nleaf; Clock::time_point deadline;A ex;
struct Cost{int a[14];};
bool attainable(const A& lo,const A& hi,const Direction& D,bool price){
 // Integral Lagrangian upper bound. Each fixed line contributes its
 // exact cross term to every incident plane. For unfixed lines bound
 // the omitted cross term using both the pencil cap and plane floors.
 int u=D.u,v=D.v,base=2197*u-220*v,weight[41]={};
 Cost val[69]={};int chosen[69],best[69],sum=base;
 for(int j=0;j<28;j++){
  int sl=0,sh=0;for(int f:inc[j]){sl+=lo[28+f];sh+=hi[28+f];}
  int anchor=lo[j]==hi[j]?D.q[lo[j]]:0;
  for(int f:inc[j])weight[f]+=anchor;
  for(int t=lo[j];t<=hi[j];t++){
   int w=D.q[t]-anchor,lower=sl;
   if(w<0)for(int f:inc[j])lower+=max(0,t-lo[28+f]);
   val[j].a[t]=D.g[j][t]+w*(w>=0?min(sh,13+int(inc[j].size()-1)*t):lower);
  }
 }
 for(int f=0;f<41;f++)for(int t=lo[28+f];t<=hi[28+f];t++)
  val[28+f].a[t]=D.f[t]+weight[f]*t;
 auto update=[&](int j){int b=INT_MIN,h=-1;for(int t=lo[j];t<=hi[j];t++)
   if(val[j].a[t]>b){b=val[j].a[t];h=t;}
  best[j]=b;chosen[j]=h;};
 for(int j=0;j<69;j++){update(j);sum+=best[j];}
 int target=u+v;
 if(sum<target)return false;
 if(!price)return true;
 // Only buy a valid packing row when it decreases the certified
 // maximum. Recompute the maximizing heights after each purchase.
 for(int pass=0;pass<2;pass++){
  bool changed=false;
  for(auto&r:rows){
   int demand=-r.k,range=0;
   for(int a=0;a<r.n;a++){
    int j=r.id[a];demand+=r.w[a]*chosen[j];range+=hi[j]>lo[j];
   }
   if(demand<=0||range<2)continue;
   int savings=0,at=0;
   for(int step=1;step<=512;step*=2){
    int gain=-step*r.k;
    for(int a=0;a<r.n;a++){
     int j=r.id[a],w=step*r.w[a],mx=INT_MIN;
     for(int t=lo[j];t<=hi[j];t++)mx=max(mx,val[j].a[t]-w*t);
     gain+=best[j]-mx;
    }
    if(gain<=savings)break;
    savings=gain;at=step;
   }
   if(at){
    changed=true;sum-=savings;if(sum<target)return false;
    for(int a=0;a<r.n;a++){int j=r.id[a],w=at*r.w[a];
     for(int t=lo[j];t<=hi[j];t++)val[j].a[t]-=w*t;update(j);}
   }
  }
  if(!changed)break;
 }
 return true;
}
int dfs(A lo,A hi,int depth){
 ++ns;if((ns&127)==1 && Clock::now()>deadline)return -1;
 if(!prop(lo,hi)){np++;return 0;}
 for(const auto&d:dirs)if(!attainable(lo,hi,d,false)){nj++;return 0;}
 for(const auto&d:dirs)if(!attainable(lo,hi,d,true)){nprice++;return 0;}
 int j=-1,bscore=-1,cut=0;
 for(int i=0;i<69;i++)if(lo[i]<hi[i]){
  int s,t;
  if(i<28 && hi[i]>=2){s=150+4*hi[i]+int(inc[i].size());t=max(lo[i],1);}
  else if(i>=28){int w=0;for(int l:ed[i-28])w+=lo[l]*lo[l];
   s=50+int(ed[i-28].size())+min(25,w)+2*(hi[i]-lo[i]);t=(lo[i]+hi[i])/2;}
  else{s=20;t=0;}
  if(s>bscore){j=i;bscore=s;cut=t;}
 }
 if(j<0){ex=lo;++nleaf;return 1;}
 A h=hi;h[j]=cut;int s=dfs(lo,h,depth+1);if(s)return s;
 lo[j]=cut+1;return dfs(lo,hi,depth+1);
}
int main(){
 int n;if(scanf("%d",&n)!=1)return 2;
 for(int&i:lm)if(scanf("%d",&i)!=1)return 2;
 for(int&i:hm)if(scanf("%d",&i)!=1)return 2;
 for(int j=0;j<28;j++)for(int f=0;f<41;f++)if((lm[j]&hm[f])==lm[j]){
  inc[j].push_back(f);ed[f].push_back(j);}
 rows.resize(n);for(auto&r:rows){if(scanf("%d%d",&r.k,&r.n)!=2||r.n>12)return 2;
  for(int a=0;a<r.n;a++)if(scanf("%d%d",r.id+a,r.w+a)!=2)return 2;}
 for(auto z:vector<pair<int,int>>{{0,1},{1,12},{1,10},{1,15},{1,9},{1,18},{1,24},{1,8},{1,32},{1,0}})
  dirs.emplace_back(z.first,z.second);
 int k,sec;
 while(scanf("%d%d",&k,&sec)==2){
  A lo{},hi{};hi.fill(M);fill(hi.begin(),hi.begin()+28,3);ns=np=nj=nprice=nleaf=0;
  for(int a=0;a<k;a++){int j,t;if(scanf("%d%d",&j,&t)!=2)return 2;lo[j]=hi[j]=t;}
  deadline=Clock::now()+chrono::seconds(sec);
  int res=dfs(lo,hi,0);printf("%d %lld %lld %lld %lld",res,ns,np,nj,nprice);
  if(res==1)for(int t:ex)printf(" %d",t);puts("");fflush(stdout);
 }
}
'''
cases=[[("12",4),("45",5)],[("12",4),("36",5)],[("12",4),("46",5)],
       [("12",4),("48",5)],[("12",5),("46",4)],[("13",4),("26",5)],
       [("24",4),("15",5)]]+[[(s,6)] for s in ("12","13","24","15","26")]+[[]]
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    data=[str(len(rows))," ".join(map(str,L))," ".join(map(str,H))]
    for k,r in sorted(rows,key=lambda a:(len(a[1]),a)):
        data.append(" ".join(map(str,[k,len(r),*(x for term in r for x in term)])))
    shared="\n".join(data)+"\n"
    for B in cases:
        req=[len(B),17 if len(B)==2 else 20]
        for s,b in B:req.extend((idx[mask(s)],b))
        out=subprocess.run([str(path/"s")],input=shared+" ".join(map(str,req))+"\n",
                           capture_output=True,text=True,check=True)
        print(B,"status (-1 budget, 0 closed, 1 leaf), nodes, packing, independent, priced:",
              out.stdout.strip(),flush=True)
```
