```python
from itertools import combinations, permutations, product
from pathlib import Path
import tempfile, subprocess

# Height 10: split the exact sign calculation by the outside height-two
# lines and the inside lines whose block has a height-two excess.
E=255
def sub(u,g): return (u&g)==u
def pts(g): return [1<<i for i in range(8) if g>>i&1]
def masks(k): return [sum(z) for z in combinations(pts(E),k)]
legs=[17<<i for i in range(4)]
X=legs[0]|legs[2]
Q=[l|j for l,j in combinations(legs,2) if l|j!=X]
L=masks(2)
H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append([sum(im[i] for i in range(8) if g>>i&1) for g in range(256)])
reps=sorted({min(f[h] for f in autos) for h in H})

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using ll=long long;
int T,L[28],H[41],il[6],n,block[41],b[28],id[256],Y[41];
vector<int> inc[28],ed[41],blocks[6];
bool sub(int x,int y){return (x&y)==x;}
int pc(int x){return __builtin_popcount(x);}
int c2(int x){return x*(x-1)/2;}
struct Pattern {int S,force,rest,over; vector<int> ls;};
int main(){
 int ns,nb;
 cin>>T; for(auto &l:L)cin>>l;for(auto &h:H)cin>>h;
 for(int i=0;i<28;i++){id[L[i]]=i;if(sub(L[i],T))il[n++]=i;}
 for(int j=0;j<41;j++){
   block[j]=-1;
   for(int i=0;i<28;i++)if(sub(L[i],H[j])){inc[i].push_back(j);ed[j].push_back(i);}
   for(int z=0;z<n;z++)if(H[j]!=T&&sub(L[il[z]],H[j])){block[j]=z;blocks[z].push_back(j);}
 }
 vector<Pattern> patterns;
 cin>>ns;
 for(int k=0;k<ns;k++){
   int S;cin>>S;
   Pattern p{S,0,0,0,{}};
   int used[6]={};
   bool ok=true;
   for(int i=0;i<28;i++)if(S>>i&1)p.ls.push_back(i);
   for(int j=0;j<41;j++)if(H[j]!=T){
     int ct=0;for(int i:ed[j])ct+=(S>>i&1);
     if(!ct)continue;
     int z=block[j];
     if(z<0){if(ct>=2)ok=false;p.rest++;}
     else {p.force|=1<<z;if(++used[z]>1)ok=false;}
   }
   if(ok)patterns.push_back(p);
 }
 cin>>nb;
 ll np=0,nv=0,npack=0;
 int maxV=-99999,minP=99999;
 for(int it=0;it<nb;it++){
   int allowed=0,v0=728,p0=45;
   int B[28]={};
   for(int z=0;z<n;z++){
     int x;cin>>x;b[il[z]]=x;
     if(x<=8)allowed|=1<<z;
     v0-=6*x*x;p0-=c2(x);
     for(int j:blocks[z])for(int i:ed[j])if(i!=il[z])B[i]+=x;
   }
   for(const auto &p:patterns){
     if(p.force&~allowed)continue;
     int pp=p0,vv=v0-8*p.rest;
     for(int i:p.ls){pp+=B[i]-9;vv+=8*((int)inc[i].size()-1)-12*(10-B[i]);}
     // For a line of height one, sum(c_H)<=2*k+B. If this
     // bound makes its volume contribution negative, zero dominates.
     for(int i=0;i<28;i++)if(!sub(L[i],T)&&!(p.S>>i&1)){
       int m=inc[i].size()-1;
       vv+=max(0,m-3*max(0,10-m-B[i]));
     }
     for(int extra=allowed;;extra=(extra-1)&allowed){
       if((extra&p.force)==p.force){
         int P=pp,V=vv;
         for(int z=0;z<n;z++)if(extra>>z&1){P-=b[il[z]];V-=8+12*b[il[z]];}
         if(P<0){np++;maxV=max(maxV,V);
           if(V>0){
             nv++;
             // Exact necessary disjoint-packing tests at the *minimum*
             // heights forced by this projection. For optional excess
             // twos we do not yet choose the plane that carries it.
             int ht[256]={};ht[T]=10;
             for(int z=0;z<n;z++)ht[L[il[z]]]=b[il[z]];
             for(int i:p.ls)ht[L[i]]=2;
             for(int j=0;j<41;j++)if(H[j]!=T){
               int z=block[j],forced=0;
               for(int i:ed[j])if(p.S>>i&1)forced=2;
               ht[H[j]]=(z<0?0:b[il[z]])+forced;
             }
             bool ok=true;
             for(int j=0;j<41&&ok;j++){
               for(int u=0;u<8;u++)if(H[j]>>u&1){
                 int s=0;for(int i:ed[j])if(L[i]>>u&1)s+=ht[L[i]];
                 if(s>ht[H[j]]&&!(block[j]>=0&&((extra>>block[j])&1)&&
                        s<=b[il[block[j]]]+2)&&
                    !(H[j]!=T&&s<=(block[j]<0?2:b[il[block[j]]]+1)))ok=false;
               }
             }
             for(int u=0;u<=8&&ok;u++){
               int U=u?1<<(u-1):0,dp[256]={};
               auto insert=[&](int G,int v){if(v<=0||!sub(U,G))return;
                 int s=G^U,r=255^s;
                 for(int a=r;;a=(a-1)&r){dp[a|s]=max(dp[a|s],dp[a]+v);if(!a)break;}
               };
               for(int i=0;i<28;i++)insert(L[i],ht[L[i]]);
               for(int j=0;j<41;j++)insert(H[j],ht[H[j]]);
               if(*max_element(dp,dp+256)>12)ok=false;
             }
             if(ok){npack++;minP=min(minP,P);}
           }
         }
       }
       if(!extra)break;
     }
   }
 }
 cout<<"inside vectors "<<nb<<" outside-two orbit reps "<<patterns.size()
     <<" negative-P projections "<<np<<" V-upper-positive "<<nv
     <<" pass packing "<<npack<<" max V-upper if P<0 "<<maxV
     <<" min P surviving "<<minP<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td); (d/"t.cc").write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3",str(d/"t.cc"),"-o",str(d/"t")],check=True)
    for T in reps:
        inside=[l for l in L if sub(l,T)]
        stab=[f for f in autos if f[T]==T]
        # At most one outside-only two: disjoint lines violate [empty,E]
        # with T, and intersecting ones span a plane meeting T in <=1
        # point, of height <=2, contradicting [their common point,H].
        # At most one crossing two per p in T by [p,E].
        outside=pts(E^T)
        patterns=set()
        for o in [0]+[l for l in L if not l&T]:
            for ys in product([0]+outside,repeat=T.bit_count()):
                ss=[p|y for p,y in zip(pts(T),ys) if y]+([o] if o else [])
                val=sum(1<<L.index(l) for l in ss)
                if val in patterns:continue
                patterns.add(min(sum(1<<L.index(f[l]) for l in ss) for f in stab))
        vs=[]
        # These inside vectors are *labeled*; it is safe to quotient the
        # outside pattern alone because every inside vector is tested.
        def fill(bs):
            if len(bs)==len(inside):
                vs.append(bs);return
            l=inside[len(bs)]
            for b in range(11):
                new=bs+(b,)
                if any(sum(x for k,x in zip(inside,new) if k&p)>10 for p in pts(T)):break
                if any(x+b>10 for k,x in zip(inside,bs) if not l&k):break
                fill(new)
        fill(())
        data=[T,*L,*H,len(patterns),*sorted(patterns),len(vs)]
        text=" ".join(map(str,data))+"\n"+"\n".join(" ".join(map(str,v)) for v in vs)
        print("T="+''.join(str(i+1) for i in range(8) if T>>i&1),flush=True)
        try:
            q=subprocess.run([str(d/"t")],input=text,text=True,capture_output=True,timeout=44,check=True)
            print(q.stdout.strip(),flush=True)
        except subprocess.TimeoutExpired:
            print("unfinished (not an exclusion)",flush=True)
```
