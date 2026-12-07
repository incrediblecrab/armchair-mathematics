```python
from itertools import combinations,permutations,product
from fractions import Fraction as F
from math import comb,lcm
import ctypes as ct, subprocess, tempfile, os, time
import numpy as np
from scipy.optimize import linprog

# Extend pair charging to nonuniform pentad heights >=4. A branch budget
# only weakens the result: at a cutoff retain the node's proved upper bound.
src=r'''
#include <algorithm>
#include <cstring>
using namespace std;
static const int N=16, J=9, U=9*16*25*49*4;
struct Row {int a,n,f[N],hm[N],mu[N],tc[J],base[J],nz[J],inc[J][N],ki[J],meet[N][N],cst[13],best=0,limit; long long nodes=0,cuts=0;
void solve(int *low,int *high,int *tt,int *cap,int active,int &used){
 ++nodes;
 int sl=0,sb[J],nl[N],nh[N];
 for(int iter=0;;iter++){
   sl=0;for(int j=0;j<J;j++){if(tt[j]>cap[j])return;sl+=tt[j];}
   if(sl>a)return;
   for(int i=0;i<n;i++){int x=0;for(int j=0;j<J;j++)if(mu[i]>>j&1)x+=tt[j];
       low[i]=max(low[i],x);high[i]=min(high[i],a-sl+x);
       if(low[i]>high[i])return;}
   bool upd=false;
   for(int j=0;j<J;j++){
     int s=0,k=ki[j];for(int v=0;v<k;v++)s+=low[inc[j][v]];
     sb[j]=s;int bound=a+(k-1)*cap[j]; if(s>bound)return;
     for(int v=0;v<k;v++){int i=inc[j][v];high[i]=min(high[i],bound-s+low[i]);}
     int req=(s-a+k-2)/(k-1);
     if(req>tt[j]){tt[j]=req;upd=true;}
   }
   for(int i=0;i<n;i++)for(int l=0;l<i;l++){
     int j=meet[i][l],v=(j<0?0:cap[j]);
     high[i]=min(high[i],a+v-low[l]);high[l]=min(high[l],a+v-low[i]);
     if(j>=0 && low[i]+low[l]-a>tt[j]){tt[j]=low[i]+low[l]-a;upd=true;}
     if(j<0){
       int x=0,mask=511^(mu[i]|mu[l]);
       while(mask){int j=__builtin_ctz(mask);x+=tt[j];mask&=mask-1;}
       high[i]=min(high[i],a-x-low[l]);high[l]=min(high[l],a-x-low[i]);
     }
   }
   for(int i=0;i<n;i++)if(low[i]>high[i])return;
   if(!upd)break;
 }
 int ub=0,id=-1,delta=-1;
 for(int i=0;i<n;i++)if(f[i]<0){
   ub+=cst[high[i]];
   if(high[i]>=4 && high[i]>low[i] && cst[high[i]]-cst[low[i]]>delta){id=i;delta=cst[high[i]]-cst[low[i]];}
 }
 for(int j=0;j<J;j++)if(active>>j&1)ub+=max(0,a+8-sb[j])*(U/9);
 if(ub<=best)return;
 if(id<0 || ++used>limit){best=ub;if(id>=0)cuts++;return;}
 int mn=max(4,low[id]),hi=high[id];
 for(int v=hi;v>=mn-(low[id]<4);v--){
    int nt[J];memcpy(nl,low,n*sizeof(int));memcpy(nh,high,n*sizeof(int));memcpy(nt,tt,sizeof(nt));
    nh[id]=v;if(v>=4)nl[id]=v;solve(nl,nh,nt,cap,active,used);
 }
}
int run(){
 cst[0]=cst[1]=cst[2]=cst[3]=0;
 for(int b=4;b<=8;b++) cst[b]=(b*(b-1)*(b-2)*(b-3)/24)*(U/(b*b));
 for(int i=0;i<n;i++)for(int l=0;l<i;l++){
   int m=mu[i]&mu[l];meet[i][l]=m?__builtin_ctz(m):-1;
 }
 for(int j=0;j<J;j++){ki[j]=0;for(int i=0;i<n;i++)if(mu[i]>>j&1)inc[j][ki[j]++]=i;}
 for(int s=0;s<512;s++){
   int tt[J],cap[J],lo[N],hi[N],tot=0,used=0;bool ok=true;
   for(int j=0;j<J;j++){
     if((s>>j&1) && (base[j] || tc[j]<3))ok=false;
     tt[j]=(s>>j&1)?3:base[j];cap[j]=tt[j]==3?3:min(2,tc[j]);
     tot+=tt[j];
   }
   if(!ok || tot>a)continue;
   for(int i=0;i<n;i++){lo[i]=max(0,f[i]);hi[i]=hm[i];}
   solve(lo,hi,tt,cap,s,used);
 }
 return best;
}};
extern "C" int price(int a,int n,int *mu,int *f,int *hm,int *tc,int *base,int limit,long long*out){
 Row r;r.a=a;r.n=n;r.limit=limit;
 copy(mu,mu+n,r.mu);copy(f,f+n,r.f);copy(hm,hm+n,r.hm);
 copy(tc,tc+9,r.tc);copy(base,base+9,r.base);
 int ans=r.run();out[0]=r.nodes;out[1]=r.cuts;return ans;
}'''
tmp=tempfile.TemporaryDirectory()
cpp=os.path.join(tmp.name,'p.cc');lib=os.path.join(tmp.name,'p.so')
open(cpp,'w').write(src)
subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',cpp,'-o',lib],check=True)
ptr=ct.POINTER(ct.c_int); lp=ct.POINTER(ct.c_longlong)
price=ct.CDLL(lib).price
price.argtypes=[ct.c_int,ct.c_int]+[ptr]*5+[ct.c_int,lp]
E,H,R=2047,47,7
def pts(m):return [i for i in range(11) if m>>i&1]
def sub(m,k):return [sum(1<<i for i in u) for u in combinations(pts(m),k)]
old=sorted({((h<<i)|(h>>(11-i)))&E for h in (47,115,155,213,233,331) for i in range(11)})
K=sorted(set(old)-{H}|set(sub(H,4)))
through=sorted(h for h in old if h!=H and h&R==R)
parts=list(map(pts,(R,H^R,E^H)));grp=[]
for perm in product(*(permutations(v) for v in parts)):
    pi=dict(zip(sum(parts,[]),sum(map(list,perm),[])))
    def im(m):return sum(1<<pi[j] for j in pts(m))
    if all(im(h) in old for h in old):grp.append([im(m) for m in range(2048)])
assert len({tuple(p[h] for h in through) for p in grp})==6
U=9*16*25*49*4
assert all(U%(v*v)==0 for v in range(3,9))
def upper(P,c,z,a):
    js=pts(E^P); data=[(g,b) for g,b in z.items() if b and g&P==P]
    M=np.array([[int(g>>j&1) for j in js] for g,b in data],int).reshape(-1,len(js))
    B=np.array([b for g,b in data],int); cv=[c[j] for j in js]
    sol=linprog([-float(v) for v in cv],A_ub=-M,b_ub=-B,A_eq=np.ones((1,len(js))),b_eq=[a],bounds=(0,None))
    if not sol.success: return a*max(cv)
    y=[max(F(0),F(float(-v)).limit_denominator(100000)) for v in sol.ineqlin.marginals]
    return a*max(cv[i]+sum(y[k]*int(M[k,i]) for k in range(len(y))) for i in range(len(cv)))-sum(v*int(b) for v,b in zip(y,B))
def run(a,d,lim):
    z={h:4 if h&R==R else 0 for h in sub(H,4)}
    z.update({h:3+n for h,n in zip(through,d)});z[R]=3
    def tc(t):
        return 0 if t&H==t and t!=R else min([3]+[a-b for h,b in z.items() if h&t!=t])
    def hc(h):
        return z[h] if h in z else min([a-4]+[a-b+(tc(h&g) if (h&g).bit_count()==3 else 0) for g,b in z.items() if h&g!=g])
    group=[p for p in grp if all(z[p[h]]==v for h,v in z.items())]
    val={};ctot=0;nodes=0
    for P in sub(E,2):
        rep=min(p[P] for p in group)
        if rep not in val:
            js=pts(E^rep);hs=[h for h in K if h&rep==rep]
            assert len(hs)<=16
            def arr(seq):return (ct.c_int*len(seq))(*seq)
            out=(ct.c_longlong*2)()
            k=price(a,len(hs),arr([sum(1<<i for i,j in enumerate(js) if h>>j&1) for h in hs]),
                    arr([z.get(h,-1) for h in hs]),arr([hc(h) for h in hs]),
                    arr([tc(rep|1<<j) for j in js]),arr([3 if rep|1<<j==R else 0 for j in js]),lim,out)
            val[rep]=F(k,U);nodes+=out[0];ctot+=out[1]
        val[P]=val[rep]
    w={j:upper(1<<j,{i:val[(1<<i)|(1<<j)] for i in pts(E^(1<<j))},z,a) for j in pts(E)}
    var=upper(0,w,z,a)
    base=comb(a-1,4)+4-a+sum(d)-sum(comb(3+n,4) for n in d)
    return base-int(var),str(var),nodes,ctot
start=time.monotonic()
for a,lim in [(9,12000),(10,2000),(11,150),(12,65)]:
    res=[]
    for d in combinations(range(a-2),3):
        d=tuple(v-i for i,v in enumerate(d))
        if sum(d)>a-5: continue
        if time.monotonic()-start>248:break
        q,v,n,k=run(a,d,lim);res.append((d,q))
        print("a,d,certified-Q-lower-bound,variable-loss-upper,nodes,budget-cutoffs",a,d,q,v,n,k,flush=True)
    total=sum(1 for x in product(range(a-4),repeat=3) if list(x)==sorted(x) and sum(x)<=a-5)
    print("a / cases treated / total / certified nonnegative / unresolved",a,len(res),total,
          sum(q>=0 for d,q in res),[(d,q) for d,q in res if q<0],flush=True)
    if time.monotonic()-start>248:break
tmp.cleanup()
```
