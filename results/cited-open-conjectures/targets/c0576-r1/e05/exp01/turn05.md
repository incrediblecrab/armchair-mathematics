```python
from itertools import combinations, permutations, product
from pathlib import Path
import tempfile, subprocess

E=255
def sub(x,y): return x&y==x
def pts(g): return [1<<i for i in range(8) if g>>i&1]
def masks(k): return [sum(c) for c in combinations(pts(E),k)]
legs=[17<<i for i in range(4)]
X=legs[0]|legs[2]
Q=[i|j for i,j in combinations(legs,2) if i|j!=X]
L=masks(2)
H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append([sum(im[i] for i in range(8) if g>>i&1) for g in range(256)])
reps=sorted({min(f[h] for f in autos) for h in H})

# If all line heights are fixed, increasing one c by one changes V by
# 3 sum_{l in H} b_l^2 -3c^2-3c-1. The minimum locally feasible c
# already satisfies c^2>=sum b_l^2: take [empty,H] weights, multiply
# each edge inequality by b_l, and then use the point-star inequalities.
# Lowering planes to their local minima thus increases V and preserves
# every interval constraint. At residual budget two it also preserves P
# if the inside blocks carrying a two-excess and their sites stay fixed.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using ll=long long;
int T,L[28],H[41],il[6],n,block[41],ind[256],b[28],lo[41],hi[41],B[28],xmask;
vector<int> ed[41],inc[28],bs[6];
bool sub(int x,int y){return (x&y)==x;}
int pc(int x){return __builtin_popcount(x);}
int c2(int x){return x*(x-1)/2;}
struct Pat{int S,force,rest,site[6];vector<int> ls;};
vector<Pat> pats;
int passP,passV,probe,printCt;
ll nodes,leaf,passpack;
int xmax=-10000,LP;
int loc(int j){ // maximum of stars and disjoint edge sums
 int best=0,star[8]={};
 for(int i:ed[j])if(b[i]>0){
   int l=L[i];star[__builtin_ctz(l)]+=b[i];star[31-__builtin_clz(l)]+=b[i];
   for(int k:ed[j])if(k<i&&!(l&L[k])&&b[k]>0)best=max(best,b[i]+b[k]);
 }
 return max(best,*max_element(star,star+8));
}
bool pack(int *c){
 for(int u=0;u<=8;u++){
   int U=u?1<<(u-1):0,dp[256]={};
   auto add=[&](int G,int v){if(v<=0||!sub(U,G))return true;
     int s=G^U,r=255^(s|U);
     for(int a=r;;a=(a-1)&r){int val=dp[a]+v;if(val>12)return false;
       dp[a|s]=max(dp[a|s],val);if(!a)break;}return true;};
   for(int i=0;i<28;i++)if(!add(L[i],b[i]))return false;
   for(int j=0;j<41;j++)if(!add(H[j],c[j]))return false;
 }
 return true;
}
void dfs(int V0,int depth){
 ++nodes;
 int low[41],high[41],c[41],cost=0,slack[6]={};
 for(int j=0;j<41;j++){
   if(H[j]==T){c[j]=10;low[j]=high[j]=0;continue;}
   int z=block[j],base=z<0?0:b[il[z]];
   low[j]=max(lo[j],loc(j)-base);
   high[j]=hi[j];
   if(low[j]>high[j])return;
   if(z>=0)slack[z]+=low[j];
   c[j]=base+low[j];int e=low[j];cost+=e*e*(e+3*base);
 }
 for(int z=0;z<n;z++)if(slack[z]>2)return;
 for(int j=0;j<41;j++)if(block[j]>=0)
    high[j]=min(high[j],low[j]+2-slack[block[j]]);
 for(int p=0;p<8;p++)if(T>>p&1){
    int outs=0;for(int i=0;i<28;i++)if((L[i]>>p&1)&&!sub(L[i],T))outs+=max(0,b[i]);
    if(outs>2)return;
 }
 int bestVar=-1,bestScore=-99999,upper=V0-cost;
 int edgescore[28]={},can[28]={};
 for(int i=0;i<28;i++)if(!sub(L[i],T)){
   int m=inc[i].size()-1,minsum=B[i],maxsum=B[i];
   for(int j:inc[i]){minsum+=low[j];maxsum+=high[j];}
   int x=b[i],mx=(x<0?1:x);
   if(minsum>12+m*mx)return;
   if(x==0)continue;
   if(x<0){
     bool ok=true;
     for(int j:inc[i])if(!high[j])ok=false;
     if(!ok){if(minsum>12)return;continue;}
   }
   int d=max(0,12+m*mx-maxsum);
   int score=m*mx*mx*mx-3*d*mx*mx;
   if(x>=0)upper+=score;
   else{
     upper+=max(0,score);can[i]=1;edgescore[i]=score;
     int priority=score+(minsum>12?1000:0);
     if(priority>bestScore){bestScore=priority;bestVar=i;}
   }
 }
 if(upper<=0)return;
 if(!pack(c))return;
 if(bestVar>=0){
    int i=bestVar;
    b[i]=1;dfs(V0,depth+1);
    b[i]=0;dfs(V0,depth+1);
    b[i]=-1;return;
 }
 leaf++;
 int V=V0-cost;
 for(int i=0;i<28;i++)if(b[i]>0&&!sub(L[i],T)){
    int m=inc[i].size()-1,d=12+m*b[i]-B[i];
    for(int j:inc[i])d-=low[j];
    assert(d>=0);
    V+=m*b[i]*b[i]*b[i]-3*d*b[i]*b[i];
 }
 xmax=max(xmax,V);
 if(V>0){
    bool xs=false;
    for(int i=0;i<28;i++)if(b[i]>0&&sub(L[i],85))xs=true;
    for(int j=0;j<41;j++)if(c[j]>0&&sub(H[j],85))xs=true;
    // At a canonical leaf, unused e=1 can have carried X support.
    // Do not filter it out: exclude a shard only if *all* leaves fail.
    passpack++;
    if(printCt++<3){
      cout<<"RELAXATION V="<<V<<" P="<<LP<<" X="<<xs<<" b(mask:value)";
      for(int i=0;i<28;i++)if(b[i]>0)cout<<" "<<L[i]<<":"<<b[i];
      cout<<" c";for(int j=0;j<41;j++)if(c[j])cout<<" "<<H[j]<<":"<<c[j];cout<<endl;
    }
 }
}
void sites(int z,int extra,const Pat&p,int v0){
 if(z==n){probe++;dfs(v0,0);return;}
 if(!(extra>>z&1)){sites(z+1,extra,p,v0);return;}
 for(int j:bs[z])if(p.site[z]<0||p.site[z]==j){
   for(int k:bs[z])hi[k]=lo[k]=(k==j?2:0);
   sites(z+1,extra,p,v0);
 }
 for(int j:bs[z]){lo[j]=(p.site[z]==j?2:0);hi[j]=max(1,lo[j]);}
}
int main(){
 cin>>T;for(int &l:L)cin>>l;for(int &h:H)cin>>h;
 for(int i=0;i<28;i++){ind[L[i]]=i;if(sub(L[i],T))il[n++]=i;}
 for(int j=0;j<41;j++){
   block[j]=-1;for(int i=0;i<28;i++)if(sub(L[i],H[j])){ed[j].push_back(i);inc[i].push_back(j);}
   for(int z=0;z<n;z++)if(H[j]!=T&&sub(L[il[z]],H[j])){block[j]=z;bs[z].push_back(j);}
 }
 int ns,nb;cin>>ns;
 for(int s=0;s<ns;s++){
   Pat p{};fill(p.site,p.site+6,-1);cin>>p.S;
   for(int i=0;i<28;i++)if(p.S>>i&1)p.ls.push_back(i);
   bool ok=true;
   for(int j=0;j<41;j++){
     int ct=0;for(int i:ed[j])ct+=p.S>>i&1;
     if(!ct)continue;int z=block[j];
     if(z<0){if(ct>=2)ok=false;p.rest++;}
     else{if(p.site[z]>=0)ok=false;p.site[z]=j;p.force|=1<<z;}
   }
   if(ok)pats.push_back(p);
 }
 cin>>nb;
 for(int it=0;it<nb;it++){
   int v0=728,p0=45,allow=0;fill(B,B+28,0);
   for(int z=0;z<n;z++){
     int x;cin>>x;b[il[z]]=x;
     v0-=6*x*x;p0-=c2(x);if(x<=8)allow|=1<<z;
     for(int j:bs[z])for(int i:ed[j])if(i!=il[z])B[i]+=x;
   }
   for(auto &p:pats){
     if(p.force&~allow)continue;
     int pp=p0,vu=v0-8*p.rest;
     for(int i:p.ls){pp+=B[i]-9;vu+=8*((int)inc[i].size()-1)-12*(10-B[i]);}
     for(int i=0;i<28;i++)if(!sub(L[i],T)&&!(p.S>>i&1)){
       int m=inc[i].size()-1;vu+=max(0,m-3*max(0,10-m-B[i]));
     }
     for(int extra=allow;;extra=(extra-1)&allow){
       if((extra&p.force)==p.force){
         int P=pp,V=vu;
         for(int z=0;z<n;z++)if(extra>>z&1){P-=b[il[z]];V-=8+12*b[il[z]];}
         if(P<0){passP++;if(V>0){
           passV++;LP=P;
           for(int i=0;i<28;i++)if(!sub(L[i],T))b[i]=(p.S>>i&1)?2:-1;
           for(int j=0;j<41;j++){
             lo[j]=0;for(int i:ed[j])if(p.S>>i&1)lo[j]=2;
             hi[j]=(block[j]<0?2:max(1,lo[j]));
           }
           sites(0,extra,p,v0);
         }}
       }
       if(!extra)break;
     }
   }
 }
 cout<<"patterns "<<pats.size()<<" Pneg "<<passP<<" crude-positive "<<passV
     <<" site assignments "<<probe<<" dfs "<<nodes<<" leaves "<<leaf
     <<" positive leaves "<<passpack<<" max tested leaf V "<<xmax<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td);(d/"t.cc").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17",str(d/"t.cc"),"-o",str(d/"t")],check=True)
    for T in reps:
        inside=[l for l in L if sub(l,T)]
        stab=[f for f in autos if f[T]==T]
        seen=set(); patterns=[]
        for o in [0]+[l for l in L if not l&T]:
            for ys in product([0]+pts(E^T),repeat=T.bit_count()):
                ss=[p|y for p,y in zip(pts(T),ys) if y]+([o] if o else [])
                val=sum(1<<L.index(l) for l in ss)
                if val in seen:continue
                patterns.append(val)
                seen.update(sum(1<<L.index(f[l]) for l in ss) for f in stab)
        vs=[]
        def fill(bs):
            if len(bs)==len(inside): vs.append(bs);return
            l=inside[len(bs)]
            for b in range(11):
                new=bs+(b,)
                if any(sum(x for k,x in zip(inside,new) if k&p)>10 for p in pts(T)):break
                if any(x+b>10 for k,x in zip(inside,bs) if not l&k):break
                fill(new)
        fill(())
        data=[T,*L,*H,len(patterns),*patterns,len(vs)]
        text=" ".join(map(str,data))+"\n"+"\n".join(" ".join(map(str,v)) for v in vs)
        print("T mask",T,flush=True)
        try:
            q=subprocess.run([str(d/"t")],input=text,text=True,capture_output=True,timeout=44,check=True)
            print(q.stdout.strip(),flush=True)
        except subprocess.TimeoutExpired as e:
            print("unfinished", (e.stdout or b'').decode()[:1600],flush=True)
```
