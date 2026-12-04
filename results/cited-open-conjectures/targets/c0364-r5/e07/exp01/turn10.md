```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as ct, shutil, subprocess, time
import numpy as np

start=time.monotonic()
def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return []
    boxes=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); out=[]
    def visit(k):
        if k==len(boxes):
            out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a))); return
        i,j=boxes[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; grid[i][j]=t+1
            visit(k+1); used[t]-=1
            if len(out)==cap: return
    visit(0); return out

H=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    C={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by[sum(P[i])+sum(P[j])]:
                if len(lr(P[i],P[j],P[k],2))!=1: continue
                l=tuple(9-x for x in k[::-1])
                H.append(C[i]+C[j]+C[l])
                if i!=j: H.append(C[j]+C[i]+C[l])
H=np.array(H,dtype=np.int32)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(k*(k-1)//2 for k in b) for b in B]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

# Direct dual Hilbert-basis completion; neither a total-gap enumeration
# nor a restriction to binary sides. In unimodular starting coordinates
# z, each new halfspace is imposed by completing opposite-sign pairs.
# A sum v is reducible on its side iff an earlier u lies below it in
# every imposed slack, including the appropriately signed new slack.
# Process sums by sum(z) so no later candidate can reduce an earlier one.
# Pairs of two t=1 elements are irrelevant in the truncated monoid.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
#include <numeric>
using namespace std;
using Z=array<int,17>;
struct V { Z z; vector<int> s; int deg; };
int run(int d,int n,const int *A,int cap,int *out,int secs,int *stats) {
 using Clock=chrono::steady_clock;
 auto deadline=Clock::now()+chrono::seconds(secs);
 vector<V> G; vector<int> past,todo(n); iota(todo.begin(),todo.end(),0);
 auto make=[&](Z z){
   V v{z,vector<int>(n),0};
   for(int j=0;j<d;j++) { v.deg+=z[j];
     if(z[j]) for(int i=0;i<n;i++) v.s[i]+=A[i*d+j]*z[j];
   } return v;
 };
 for(int j=0;j<d;j++){Z z{}; z[j]=1; G.push_back(make(z));}
 int steps=0; long long tried=0;
 while(!todo.empty()){
   if(Clock::now()>=deadline) return -1;
   vector<int> left; int cut=-1; double best=1e200;
   for(int i:todo){
     int np[2]={},nm[2]={}; double avp=0,avm=0;
     for(auto &v:G) {int s=v.s[i],t=v.z[d-1];
       if(s>0){np[t]++; avp+=s;}
       if(s<0){nm[t]++; avm-=s;}
     }
     if(!nm[0]&&!nm[1]) continue;
     left.push_back(i);
     double pairs=double(np[0])*nm[0]+double(np[0])*nm[1]+double(np[1])*nm[0];
     double score=(1+pairs)*(1+.12*avm/(nm[0]+nm[1]))*
                            (1+.05*avp/(1+np[0]+np[1]));
     if(score<best){best=score; cut=i;}
   }
   todo.swap(left); if(cut<0)break;
   todo.erase(find(todo.begin(),todo.end(),cut));
   vector<V> pool=move(G); vector<int> pos,neg,zero;
   auto place=[&](int i){ (pool[i].s[cut]>0?pos:pool[i].s[cut]<0?neg:zero).push_back(i); };
   for(int i=0;i<(int)pool.size();i++)place(i);
   map<int,set<Z>> queue;
   size_t pending=0;
   auto pairup=[&](int i,int j){
     const auto &a=pool[i], &b=pool[j];
     if(a.z[d-1]+b.z[d-1]>1)return;
     Z z{}; for(int k=0;k<d;k++) z[k]=a.z[k]+b.z[k];
     pending+=queue[a.deg+b.deg].insert(z).second;
   };
   for(int i:pos)for(int j:neg){
     pairup(i,j);
     if(pending>250000)return -2;
   }
   auto reduces=[&](const V &u,const V &v){
     if(u.deg>=v.deg || abs(u.s[cut])>abs(v.s[cut]))return false;
     for(int j=0;j<d;j++)if(u.z[j]>v.z[j])return false;
     for(auto it=past.rbegin();it!=past.rend();++it)if(u.s[*it]>v.s[*it])return false;
     return true;
   };
   while(!queue.empty()){
     auto it=queue.begin(); set<Z> batch=move(it->second); queue.erase(it);
     pending-=batch.size();
     for(const Z &z:batch){
       if((++tried&511)==0 && Clock::now()>=deadline)return -1;
       V v=make(z); int h=v.s[cut]; bool skip=false;
       for(int i:zero)if(reduces(pool[i],v)){skip=true;break;}
       if(skip)continue;
       if(h)for(int i:(h>0?pos:neg))if(reduces(pool[i],v)){skip=true;break;}
       if(skip)continue;
       int id=pool.size(); pool.push_back(move(v)); place(id);
       if(h)for(int j:(h>0?neg:pos))pairup(id,j);
       if(pending>250000 || pool.size()>80000)return -2;
     }
   }
   G.clear(); G.reserve(pos.size()+zero.size());
   for(int i:pos)G.push_back(move(pool[i]));
   for(int i:zero)G.push_back(move(pool[i]));
   past.push_back(cut); steps++;
   stats[0]=steps; stats[1]=todo.size(); stats[2]=G.size();
 }
 int count=0; for(auto &v:G)if(v.z[d-1]){
   if(count<cap)copy_n(v.z.begin(),d,out+count*d);
   count++;
 }
 stats[3]=G.size()-count; return count;
}
extern "C" int basis(int d,int n,const int *A,int cap,int *out,int secs,int *stats){
 return run(d,n,A,cap,out,secs,stats);
}
'''
def normrows(F):
    F=np.array(F,dtype=np.int32)
    F=F[np.any(F,axis=1)]
    return np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)

def chart(p):
    cols=[7*k+j for k,m in enumerate(p) for j in range(7) if m>>j&1]
    F=H[:,cols]; d=len(cols)
    # Start with all but one gap minus t, one actual Horn slack minus t,
    # and t itself. A pivot of +/-1 in the 8-scaled Horn row makes this
    # a lattice isomorphism: the trace-lattice index is exactly eight.
    # Among unimodular choices prefer the one whose unit rays already
    # satisfy the most restricted inequalities.
    w=np.array([j%7+1 for j in cols])
    rows=np.column_stack((F,np.full(len(F),-8)))
    U=normrows(np.vstack((rows,np.column_stack((np.eye(d,dtype=int),-np.ones(d,dtype=int))))))
    choices=np.argwhere(abs(F[:36])==1)
    if not len(choices): choices=np.argwhere(abs(F)==1)
    if not len(choices): return None
    best=None
    for i,j in choices[::max(1,len(choices)//55)]:
        h=F[i]; z=list(range(d)); z.remove(j)
        T=np.zeros((d+1,d+1),dtype=np.int32)
        T[z,range(d-1)]=1; T[z,-1]=1; T[-1,-1]=1
        T[j,:d-1]=-h[z]*h[j]
        T[j,d-1]=8*h[j]; T[j,-1]=(8-int(sum(h[z])))*h[j]
        W=U@T
        score=int(np.maximum(-W,0).sum())
        if best is None or score<best[0]: best=score,T,W
    _,T,W=best
    assert np.all(w@T[:-1]%8==0)
    W=normrows(W)
    W=W[np.any(W<0,axis=1)]
    return cols,T,np.ascontiguousarray(W)

def triple(cols,x):
    v=[0]*21
    for j,k in zip(cols,x): v[j]=int(k)
    W=[tuple(sum(v[7*i+j:7*i+7]) for j in range(8)) for i in range(3)]
    d,r=divmod(sum(map(sum,W)),8)
    a,c,b=sorted(W,key=sum,reverse=True)
    nu=tuple(d-u for u in c[::-1])
    assert not r and nu[-1]>=0
    return a,b,nu

with TemporaryDirectory(prefix="s8_dual_") as tmp:
    path=Path(tmp); (path/"hb.cpp").write_text(src)
    subprocess.run([shutil.which("c++"),"-O3","-std=c++14","-fPIC","-shared",str(path/"hb.cpp"),
                    "-o",str(path/"hb.so")],check=True)
    fn=ct.CDLL(str(path/"hb.so")).basis
    ar=np.ctypeslib.ndpointer(np.int32,flags="C_CONTIGUOUS")
    fn.argtypes=[ct.c_int,ct.c_int,ar,ct.c_int,ar,ct.c_int,ar]
    fn.restype=ct.c_int
    # Independent control: x>=0,t>=0 and 2*x>=3*t, x<=4*t+y
    # in coordinates (x,y,t). Minimal t=1 points are (2,0),(3,0),(4,0).
    # All higher x are reducible by (1,1,0).
    A=np.array([[2,0,-3],[-1,1,4]],dtype=np.int32)
    out=np.empty((16,3),dtype=np.int32); stats=np.zeros(4,dtype=np.int32)
    n=fn(3,2,A,len(out),out,5,stats)
    assert sorted(map(tuple,out[:n]))==[(2,0,1),(3,0,1),(4,0,1)],(n,out[:n])
    # Pilot within the surviving gap range; these are NOT presumed to be
    # the previous log's unlabelled representatives.
    pilots=[(69,77,91),(35,78,107),(71,77,79),(13,31,124)]
    for p in pilots:
        assert p in pats
        ch=chart(p)
        if ch is None:
            print("no starting chart",p,flush=True); continue
        cols,T,A=ch; d=len(cols); cap=80000
        out=np.empty((cap,d+1),dtype=np.int32); stats=np.zeros(4,dtype=np.int32)
        ts=time.monotonic(); n=fn(d+1,len(A),A,cap,out,33,stats)
        print("pilot",p,"restricted inequalities",len(A),"completion status",n,
              "(negative = limit, not a basis)","cuts/remaining/current size/closed final",stats.tolist(),
              "seconds",round(time.monotonic()-ts,1),flush=True)
        if n<0 or n>cap: continue
        X=out[:n]@T.T
        hist=Counter(); weakest=None
        for x in X:
            assert x[-1]==1 and min(x[:-1])>=1 and (H[:,cols]@x[:-1]).min()>=8
            tr=triple(cols,x[:-1]); tabs=lr(*tr); hist[len(tabs)]+=1
            if weakest is None or len(tabs)<weakest[0]: weakest=(len(tabs),tr,tabs)
        print("COMPLETE degree-one basis",n,"capped coefficient histogram",dict(hist),
              "weakest",weakest,flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
