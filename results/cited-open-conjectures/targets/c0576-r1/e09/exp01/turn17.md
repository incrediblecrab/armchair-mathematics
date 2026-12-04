```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

# Finish the m=6, b_26=6 shard and test saturated-line shards at
# larger tallest heights. If b_J=m, all planes on J have height m.
# Every other line coplanar with J has height zero, and every plane
# not containing J has height <=13-m by packing on [H intersect J,E].
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
p=[1<<i for i in range(8)]
L=[s|t for s,t in combinations(p,2)]
pairs=list(map(mask,("15","26","37","48")))
quad={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
H=sorted(quad|{sum(t) for t in combinations(p,3) if not any(sub(sum(t),h) for h in quad)})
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
#include <map>
#include <climits>
using namespace std;
using A=array<int,69>;using Clock=chrono::steady_clock;
struct Row{int k,n,id[12],w[12];};
vector<Row> R0,R;
int lm[28],hm[41];vector<int> inc[28],ed[41];int k[28];
int c2(int t){return t*(t-1)/2;}int c3(int t){return t*(t-1)*(t-2)/6;}
struct Dir{
 int u,v,g[28][14],q[14],f[14];
 Dir(int a,int b):u(a),v(b){
 for(int t=0;t<=13;t++){q[t]=3*u*t*t-v*c2(t);f[t]=v*c3(t)-u*t*t*t;}
 for(int j=0;j<28;j++)for(int t=0;t<=13;t++)
  g[j][t]=u*(-39*t*t-2*k[j]*t*t*t)+v*((12+k[j]*t)*c2(t)-k[j]*c3(t));
 }
}; vector<Dir> ds;
bool prop(A& lo,A& hi){
 bool ch;
 do{ch=false;for(auto&r:R){
  int sl=r.k;
  for(int a=0;a<r.n;a++){int j=r.id[a],w=r.w[a];sl-=w*(w>0?lo[j]:hi[j]);}
  if(sl<0)return false;
  for(int a=0;a<r.n;a++){int j=r.id[a],w=r.w[a];
   if(w>0){int h=lo[j]+sl/w;if(h<hi[j]){hi[j]=h;ch=true;}}
   else{int l=hi[j]-sl/(-w);if(l>lo[j]){lo[j]=l;ch=true;}}
  }
 }}while(ch);return true;
}
void compress(const A&lo,const A&hi){
 map<vector<pair<int,int>>,int> mp;
 for(auto&r:R){
  int cap=r.k,worst=0;vector<pair<int,int>> k;
  for(int a=0;a<r.n;a++){
   int j=r.id[a],w=r.w[a];
   if(lo[j]==hi[j])cap-=w*lo[j];else{k.emplace_back(j,w);worst+=w*(w>0?hi[j]:lo[j]);}
  }
  if(worst<=cap)continue;
  auto it=mp.find(k);if(it==mp.end())mp[k]=cap;else it->second=min(cap,it->second);
 }
 R.clear();for(auto&item:mp){Row r{};r.k=item.second;
 for(auto [j,w]:item.first){r.id[r.n]=j;r.w[r.n++]=w;}R.push_back(r);}
 stable_sort(R.begin(),R.end(),[](auto&a,auto&b){return a.n<b.n;});
}
long long ns,rawcut,priced; Clock::time_point deadline;A ex;
struct Cost{int a[14];};
bool bound(const A&lo,const A&hi,const Dir&D,bool price){
 int sum=2197*D.u-220*D.v,wt[41]={},best[69],choice[69];Cost val[69];
 for(int j=0;j<28;j++){
  int sl=0,sh=0;for(int f:inc[j]){sl+=lo[28+f];sh+=hi[28+f];}
  int anchor=D.q[lo[j]];
  for(int f:inc[j])wt[f]+=anchor;
  for(int t=lo[j];t<=hi[j];t++){
   int w=D.q[t]-anchor,s=sl;
   if(w<0)for(int f:inc[j])s+=max(0,t-lo[28+f]);
   val[j].a[t]=D.g[j][t]+w*(w>=0?min(sh,13+k[j]*t):s);
  }
 }
 for(int f=0;f<41;f++)for(int t=lo[28+f];t<=hi[28+f];t++)val[28+f].a[t]=D.f[t]+wt[f]*t;
 auto upd=[&](int j){int b=INT_MIN,h=-1;for(int t=lo[j];t<=hi[j];t++)
   if(val[j].a[t]>b){b=val[j].a[t];h=t;}
  best[j]=b;choice[j]=h;};
 for(int j=0;j<69;j++){upd(j);sum+=best[j];}
 int target=D.u+D.v;if(sum<target)return false;if(!price)return true;
 for(int pass=0;pass<2;pass++){bool ch=false;
  for(auto&r:R){
   int demand=-r.k,nn=0;
   for(int a=0;a<r.n;a++){int j=r.id[a];demand+=r.w[a]*choice[j];nn+=hi[j]>lo[j];}
   if(demand<=0||nn<2)continue;
   int savings=0,at=0;
   for(int step=1;step<=512;step*=2){
    int gain=-step*r.k;
    for(int a=0;a<r.n;a++){
     int j=r.id[a],w=step*r.w[a],mx=INT_MIN;
     for(int t=lo[j];t<=hi[j];t++)mx=max(mx,val[j].a[t]-w*t);
     gain+=best[j]-mx;
    }
    if(gain<=savings)break;savings=gain;at=step;
   }
   if(at){ch=true;sum-=savings;if(sum<target)return false;
    for(int a=0;a<r.n;a++){int j=r.id[a],w=at*r.w[a];
     for(int t=lo[j];t<=hi[j];t++)val[j].a[t]-=w*t;upd(j);}
   }
  }if(!ch)break;
 }
 return true;
}
int dfs(A lo,A hi){
 ns++;if((ns&255)==1 && Clock::now()>deadline)return -1;
 if(!prop(lo,hi))return 0;
 for(auto&d:ds)if(!bound(lo,hi,d,false)){rawcut++;return 0;}
 for(auto&d:ds)if(!bound(lo,hi,d,true)){priced++;return 0;}
 int j=-1,score=-1,cut=0;
 for(int i=0;i<69;i++)if(lo[i]<hi[i]){
  int s,t;
  if(i<28&&hi[i]>=2){s=150+4*hi[i]+k[i];t=max(lo[i],1);}
  else if(i>=28){int w=0;for(int a:ed[i-28])w+=lo[a]*lo[a];
   s=50+int(ed[i-28].size())+min(25,w)+2*(hi[i]-lo[i]);t=(lo[i]+hi[i])/2;}
  else{s=20;t=0;}
  if(s>score){j=i;score=s;cut=t;}
 }
 if(j<0){ex=lo;return 1;}
 A h=hi;h[j]=cut;int s=dfs(lo,h);if(s)return s;lo[j]=cut+1;return dfs(lo,hi);
}
int main(){
 int n;if(scanf("%d",&n)!=1)return 2;
 for(int&i:lm)if(scanf("%d",&i)!=1)return 2;
 for(int&i:hm)if(scanf("%d",&i)!=1)return 2;
 for(int i=0;i<28;i++)for(int f=0;f<41;f++)if((lm[i]&hm[f])==lm[i]){
  inc[i].push_back(f);ed[f].push_back(i);}
 for(int i=0;i<28;i++)k[i]=int(inc[i].size())-1;
 R0.resize(n);for(auto&r:R0){if(scanf("%d%d",&r.k,&r.n)!=2||r.n>12)return 2;
  for(int a=0;a<r.n;a++)if(scanf("%d%d",r.id+a,r.w+a)!=2)return 2;}
 for(auto [u,v]:vector<pair<int,int>>{{0,1},{1,12},{1,10},{1,15},{1,9},{1,18},{1,24},{1,8},{1,32},{1,0}})
  ds.emplace_back(u,v);
 int J,m,cap,sec;
 while(scanf("%d%d%d%d",&J,&m,&cap,&sec)==4){
  A lo{},hi{};hi.fill(min(m,13-m));fill(hi.begin(),hi.begin()+28,min(cap,13-m));
  lo[J]=hi[J]=m;
  for(int f:inc[J]){
   lo[28+f]=hi[28+f]=m;
   for(int i:ed[f])if(i!=J)hi[i]=0;
  }
  R=R0;if(!prop(lo,hi))return 3;compress(lo,hi);ns=rawcut=priced=0;
  deadline=Clock::now()+chrono::seconds(sec);
  int st=dfs(lo,hi);printf("status=%d nodes=%lld independentCuts=%lld pricedCuts=%lld activeRows=%zu",
   st,ns,rawcut,priced,R.size());
  if(st==1){
   int V=2197,P=220;for(int f=0;f<41;f++){int c=ex[28+f];V-=c*c*c;P-=c3(c);}
   for(int j=0;j<28;j++){int b=ex[j],delta=13+k[j]*b;
    for(int f:inc[j])delta-=ex[28+f];V+=k[j]*b*b*b-3*delta*b*b;P+=(1-delta)*c2(b)+k[j]*c3(b);}
   printf(" LEAF V=%d P=%d ordered heights:",V,P);for(int t:ex)printf(" %d",t);
  }
  puts("");fflush(stdout);
 }
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    data=[str(len(rows))," ".join(map(str,L))," ".join(map(str,H))]
    for k,r in sorted(rows,key=lambda a:(len(a[1]),a)):
        data.append(" ".join(map(str,[k,len(r),*(x for term in r for x in term)])))
    shared="\n".join(data)+"\n"
    start=monotonic()
    jobs=[(6,"26",3,95)]
    jobs += [(m,J,m,7) for m in (10,9,8,7) for J in ("12","13","24","15","26")]
    for m,J,cap,sec in jobs:
        left=int(start+266-monotonic())
        if left<1:break
        req=f"{idx[mask(J)]} {m} {cap} {min(left,sec)}\n"
        res=subprocess.run([str(path/"s")],input=shared+req,text=True,capture_output=True,check=True)
        print("m",m,"saturated line",J,"other-line cap",cap,res.stdout.strip(),
              "elapsed",round(monotonic()-start,1),flush=True)
```
