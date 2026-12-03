```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from pathlib import Path
import ctypes as C, tempfile, subprocess, shutil, time, hashlib
import numpy as np
from scipy.optimize import linprog

start=time.monotonic()

# Project the eta=1 test onto a different unbounded slice: fix only the
# spread w=mu_1-mu_8. Determinant twists normalize mu_8=lambda_8=0.
# Write d_i=nu_i-lambda_i. Strict Weyl inequalities give 1<=d_i<w.
# If some d_i is 1 or w-1, an end-rank Horn facet necessarily has slack 1.
# For w=2,3 this includes the ENTIRE Horn-strict slice.
@lru_cache(None)
def lr2(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; used=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; tab[i,j]=v
            total+=go(t+1)
            used[v]-=1; del tab[i,j]
            if total>=2: return 2
        return total
    return go(0)
F=[]
for r in range(1,8):
    ps={sum(1<<j for j in s):tuple(reversed([p-t for t,p in enumerate(s)]))
        for s in combinations(range(8),r)}
    groups=defaultdict(list)
    for k,p in ps.items(): groups[sum(p)].append(k)
    for i,a in ps.items():
        for j,b in ps.items():
            if j<i: continue
            for k in groups[sum(a)+sum(b)]:
                if lr2(a,b,ps[k])==1:
                    F.append((i,j,k))
                    if i!=j: F.append((j,i,k))
F.sort(key=lambda f:(f[0].bit_count() not in (1,7),f))
assert len(F)==8499
# Growing a common lambda/nu gap never decreases a Horn slack.
assert all(all((i&((1<<p)-1)).bit_count()>=(k&((1<<p)-1)).bit_count()
               for p in range(1,8)) for i,j,k in F)
fac=np.ascontiguousarray(F,dtype=np.int32)

src=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <numeric>
using namespace std;
static const int *F;
static int nf,cost[128],mu[8],d[8],g[7],both,width8,sz,cs;
static int first[24],best=65,tries,wit[24],hit_count=-1;
static long long ct[10];
static uint64_t digest=1469598103934665603ull;
static void hashint(int x){digest^=(unsigned)(x+1);digest*=1099511628211ull;}
static void getpart(const int *gap,int*l,int*n){
 l[7]=0;for(int j=6;j>=0;--j)l[j]=l[j+1]+gap[j];
 for(int j=0;j<8;j++)n[j]=l[j]+d[j];
}
static void save(int*out,const int*l,const int*n){
 memcpy(out,l,32);memcpy(out+8,mu,32);memcpy(out+16,n,32);
}
// Code a skew cell by its column offset in its own row. The only possible
// overlap with the row above is at offset t-g[i-1]. Thus every gap >=d[i]
// gives EXACTLY the same tableaux, not just the same coefficient.
struct Tab {
 int used[8]{},tab[8][5]{},rr[32]{},cc[32]{},above[32]{},n=0,found=0,cap;
 void dfs(int p){
   if(p==n){++found;return;}
   int i=rr[p],j=cc[p],hi=(j+1==d[i]?i:tab[i][j+1]);
   int lo=(above[p]<0?0:1+tab[i-1][above[p]]);
   for(int a=lo;a<=hi && found<cap;a++){
      if(used[a]>=mu[a] || (a && used[a]==used[a-1]))continue;
      tab[i][j]=a;++used[a];dfs(p+1);--used[a];
   }
 }
 int run(int k){
   cap=k;
   for(int i=0;i<8;i++)for(int j=d[i]-1;j>=0;--j){
     rr[n]=i;cc[n]=j;above[n]=(i?j-g[i-1]:-1);
     assert(above[n]<0 || above[n]<d[i-1]);++n;
   }
   dfs(0);return found;
 }
};
static int countLR(int k){Tab t;return t.run(k);}
static void subs(const int*a,int*v){
 v[0]=0;for(int i=1;i<256;i++)v[i]=v[i&(i-1)]+a[__builtin_ctz((unsigned)i)];
}
static int mus[256];
// Return an actual blocking Horn facet, or -1. Test the Weyl family first.
static int blocking(const int*l,const int*n,bool middle2=false){
 int ls[256],ns[256];subs(l,ls);subs(n,ns);
 for(int j=0;j<nf;j++){
    const int *p=F+3*j;int r=__builtin_popcount((unsigned)p[0]);
    if(ls[p[0]]+mus[p[1]]-ns[p[2]] < 1+(middle2 && r>=2 && r<=6))return j;
 }
 return -1;
}
static void maybe_example(){
 if(best==4 || tries>=20000)return;
 int t=0,mx=0;
 for(int i=0;i<7;i++){t+=mu[i]-d[i];mx=max(mx,t);}
 if(mx<4)return;
 ++tries;
 int l[8],n[8];getpart(g,l,n);
 if(blocking(l,n,true)>=0)return;
 int z=countLR(best);if(z>=4 && z<best){best=z;save(first,l,n);}
}
// In a cell, non-fixed gaps have g>=min+1, so both partition gaps are
// positive. At the final clipped value d[i+1] the upper bound is infinity.
// The finite witness 64 dominates for testing strict Horn feasibility:
// a slack is sum_J mu - sum_K d plus nonnegative common-gap terms, and
// the constant is >=-24. Any increasing coordinate set to 64 suffices.
static void refine(int j){
 int lg[7],l[8],n[8];
 for(int i=0;i<7;i++)
    lg[i]=((both>>i&1) && (i>=j || g[i]==d[i+1]))?64:g[i];
 getpart(lg,l,n);
 int b=blocking(l,n);
 if(b>=0){
    ++ct[4];hashint(b);hashint(j);for(int i=0;i<7;i++)hashint(lg[i]);
    return;
 }
 if(j==7){
    int z=countLR(4);assert(z<4);++ct[5+z];
    if(hit_count<0 || z==3){hit_count=z;save(wit,l,n);}
    return;
 }
 if(!(both>>j&1)){refine(j+1);return;}
 int a=g[j];
 for(int v=a;v<=d[j+1];v++){
    g[j]=v;
    if(v>a && countLR(4)>=4){++ct[3];break;}
    refine(j+1);
 }
 g[j]=a;
}
static void handle(){
 int mn=*min_element(d,d+8),mx=*max_element(d,d+8);
 if(mn!=1 && mx!=width8-1)return;
 ++ct[0];
 for(both=0;both<128;both++){
    int gl=0,gn=0;
    for(int i=0;i<7;i++){
       g[i]=max(0,d[i+1]-d[i])+((both>>i)&1);
       gl|=(g[i]>0)<<i;gn|=(g[i]+d[i]-d[i+1]>0)<<i;
    }
    if(cost[gl]>9 || cost[gn]>9 || cost[gl]+cost[gn]+cs>13)continue;
    ++ct[1];
    if(countLR(4)==4){++ct[2];maybe_example();continue;}
    refine(0);
 }
}
static void content(int i,int left){
 if(i==8){if(!left)handle();return;}
 for(int j=1;j<width8;j++){
    if(left-j<7-i || left-j>(7-i)*(width8-1))continue;
    d[i]=j;content(i+1,left-j);
 }
}
extern "C" void init(const int*f,int n){
 F=f;nf=n;
 for(int m=0;m<128;m++)for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)
    cost[m]+=!(m&((1<<j)-(1<<i)));
}
extern "C" void shape(const int*p,long long*out){
 memcpy(mu,p,32);width8=mu[0];sz=accumulate(mu,mu+8,0);
 int m=0;for(int j=0;j<7;j++)m|=(mu[j]>mu[j+1])<<j;
 cs=cost[m];assert(cs<=9);subs(mu,mus);memset(ct,0,sizeof(ct));
 content(0,sz);memcpy(out,ct,sizeof(ct));
}
extern "C" int get(int which,int*out){
 memcpy(out,which?wit:first,96);return which?hit_count:best;
}
extern "C" unsigned long long fingerprint(){return digest;}
'''
def cost(p):
    return sum(a==b for i,a in enumerate(p) for b in p[i+1:])
from itertools import combinations_with_replacement
def shapes(w):
    return [p for a in combinations_with_replacement(range(w+1),6)
            for p in [(w,)+tuple(reversed(a))+(0,)]
            if 8<=sum(p)<=8*(w-1) and cost(p)<=9]

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"projection.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","-shared","-fPIC",
                    str(path/"projection.cc"),"-o",str(path/"projection.so")],check=True)
    lib=C.CDLL(str(path/"projection.so"))
    lib.init.argtypes=[C.c_void_p,C.c_int]
    lib.shape.argtypes=[C.c_void_p,C.c_void_p]
    lib.get.argtypes=[C.c_int,C.c_void_p]
    lib.fingerprint.restype=C.c_uint64
    lib.init(fac.ctypes.data,len(F))
    for w in (2,3,4):
        stats=np.zeros(10,dtype=np.int64); done=0
        ps=shapes(w)
        for p in ps:
            if time.monotonic()-start>235: break
            a=np.ascontiguousarray(p,dtype=np.int32); out=np.zeros_like(stats)
            lib.shape(a.ctypes.data,out.ctypes.data)
            stats+=out;done+=1
        print("mu spread",w,"shapes completed",done,"/",len(ps),
              "shift vectors/cost-admissible cells/cells with four at minimum/"
              "refined upward closures with four/Horn-blocked boxes/strict leaves of counts 0,1,2,3:",
              stats[:9].tolist(),"elapsed",round(time.monotonic()-start,1),flush=True)
        if done!=len(ps): print("Last completed mu:",ps[done-1] if done else None)
    a=np.zeros(24,dtype=np.int32)
    bad=lib.get(1,a.ctypes.data)
    if bad>=0:
        candidate=a.reshape(3,8).tolist()
        print("SMALL COEFFICIENT",bad,candidate,flush=True)
    ex=lib.get(0,a.ctypes.data)
    example=a.reshape(3,8).tolist() if ex<=64 else None
    print("Gap-box blocker fingerprint:",hex(lib.fingerprint()),
          "example anticipated base count:",ex,flush=True)

# Print a fully reconstructible defect-class certificate for an actual
# surviving-region boundary, not a histogram entry or a capped SAT model.
def tableaux(l,m,n,limit=None):
    if sum(l)+sum(m)!=sum(n): return []
    cells=[(i,j) for i in range(8) for j in range(n[i]-1,l[i]-1,-1)]
    tab={};used=[0]*8;words=[]
    def go(t):
        if limit is not None and len(words)>=limit:return
        if t==len(cells):
            words.append(tuple(tab[p] for p in cells));return
        i,j=cells[t]
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),i)+1):
            if used[v]==m[v] or (v and used[v]==used[v-1]):continue
            tab[i,j]=v;used[v]+=1;go(t+1);used[v]-=1;del tab[i,j]
    go(0)
    return words
if bad==3:
    print("Candidate's three base words:",tableaux(*candidate),flush=True)
    for M in range(2,9):
        target=[list(M*np.array(v)) for v in candidate]
        stop=(M+1)*(M+2)//2+1
        count=len(tableaux(*target,limit=stop))
        print("Candidate stretch",M,"count" if count<stop else "count at least",count,flush=True)
        if count not in (2*M+1,stop-1):break

if example is not None:
    l,m,n=map(np.array,example)
    ff=np.array([sum(l[t] for t in range(8) if i>>t&1)+
                 sum(m[t] for t in range(8) if j>>t&1)-
                 sum(n[t] for t in range(8) if k>>t&1) for i,j,k in F])
    ranks=np.array([i.bit_count() for i,j,k in F])
    assert min(ff)==1 and min(ff[(ranks>1)&(ranks<7)])>=2
    fi=int(np.flatnonzero(ff==1)[0]);f=F[fi]
    V=[(i,j) for j in range(9) for i in range(9-j)]
    ix={p:i for i,p in enumerate(V)};edges=defaultdict(list)
    def tri(a,b,c):
        for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
            edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
    for i,j in V:
        if i+j<8:tri((i,j),(i+1,j),(i,j+1))
        if i+j<7:tri((i+1,j),(i,j+1),(i+1,j+1))
    rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
    R=np.zeros((84,45),dtype=int)
    for s,(a,b,c,d) in enumerate(rh):R[s,[a,b,c,d]]=[1,1,-1,-1]
    h=np.zeros(45,dtype=int)
    for s,path in enumerate(([(i,0) for i in range(9)],[(8-i,i) for i in range(9)],
                             [(0,i) for i in range(9)])):
        for t,(a,b) in enumerate(zip(path,path[1:])):
            if f[s]>>t&1:
                h[ix[b]]+=1 if s<2 else -1;h[ix[a]]-=1 if s<2 else -1
    x=linprog(np.random.default_rng(413).random(84),A_eq=R.T,b_eq=h,bounds=(0,1),method="highs").x
    S=np.flatnonzero(x>.5);assert len(S)==7 and np.array_equal(R[S].sum(axis=0),h)
    words=tableaux(l,m,n);assert len(words)==ex
    cells=[(i,j) for i in range(8) for j in range(n[i]-1,l[i]-1,-1)]
    cc=Counter()
    for word in words:
        row=np.zeros((8,8),dtype=int)
        for (i,j),v in zip(cells,word):row[i,v]+=1
        hh=np.array([sum(l[:i+j])+row[:i+j,:j].sum() for i,j in V])
        z=R@hh;assert min(z)>=0 and sum(z[S])==1
        cc[int(S[np.argmax(z[S])])]+=1
    print("Explicit unit-margin example (lambda,mu,nu):",example)
    print("Costs",list(map(cost,example)),"prefix deficits",(l+m-n).cumsum()[:-1].tolist(),
          "min slack by rank",[int(min(ff[ranks==r])) for r in range(1,8)])
    print("Facet masks in PHYSICAL index order:",f,"puzzle",S.tolist(),
          "exact counts by defect",[cc[int(s)] for s in S],"total",len(words))
    if len(words)<=16:
        print("Reverse-row LR words:",["".join(str(x+1) for x in word) for word in words])
```
