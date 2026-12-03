```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
import numpy as np
import subprocess, tempfile, pathlib

# Finish m=7 without enumerating clique-incidence matrices. Work in the
# complement F. A witness omits three vertices and leaves a subgraph of
# P4 plus isolates. For each restored edge its endpoints must be retained.
# The common K_s condition gives |N_F[x] union N_F[y]| <= 7 for xy in F.
# Strip complement isolates (universal vertices); this preserves m.
src = r'''
#include <algorithm>
#include <cstdio>
using namespace std;
int N[18],n,leaf,iso; long long generated,free_,hit,near_[25];
int pc(int x){return __builtin_popcount((unsigned)x);}
void toggle(int i,int j){N[i]^=1<<j;N[j]^=1<<i;}
bool fits(int u){
 int twice=0,noniso=0;
 for(int z=u;z;z&=z-1){
  int i=__builtin_ctz((unsigned)z),d=pc(N[i]&u);
  if(d>2)return false;
  twice+=d;noniso+=(d!=0);
  if(twice>6||noniso>4)return false;
 }
 return !(twice==6&&noniso==3);
}
bool copy(int keep){
 int all=(1<<n)-1,opts=all^keep;
 for(int a=opts;a;a&=a-1){
  int i=a&-a;
  for(int b=a^i;b;b&=b-1){
   int j=b&-b;
   for(int c=b^j;c;c&=c-1)if(fits(all^i^j^(c&-c)))return true;
  }
 }
 return false;
}
void test(){
 int twice=0;
 for(int i=0;i<n;i++){
  int deg=pc(N[i]); if(!deg||deg>5)return;twice+=deg;
  for(int z=N[i]&((1<<i)-1);z;z&=z-1)
   if(pc(N[i]|N[__builtin_ctz((unsigned)z)])>7)return;
 }
 if(twice<34)return;
 generated++;
 if(copy(0))return;
 free_++;
 for(int i=0;i<n;i++)for(int z=N[i]&((1<<i)-1);z;z&=z-1){
  int j=__builtin_ctz((unsigned)z);toggle(i,j);
  bool ok=copy((1<<i)|(1<<j));toggle(i,j);
  if(!ok)return;
 }
 hit++;printf("HIT n=%d edges=%d complement masks:",n,twice/2);
 for(int i=0;i<n;i++)printf(" %d",N[i]);puts("");fflush(stdout);
}
void attach(int i,int usedL,int usedI){
 if(iso-usedI>6-i)return;
 if(i==6){test();return;}
 attach(i+1,usedL,usedI);
 if(pc(N[i])==5)return;
 auto go=[&](int j,int l,int b){
  if(pc(N[j])==5)return;
  toggle(i,j);attach(i+1,l,b);toggle(i,j);
 };
 if(leaf)go(6,usedL,usedI);
 for(int j=0;j<min(leaf,usedL+1);j++)go(7+j,max(usedL,j+1),usedI);
 int start=6+(leaf?1+leaf:0);
 for(int j=0;j<min(iso,usedI+1);j++)go(start+j,usedL,max(usedI,j+1));
}
int main(){
 int mask;
 while(scanf("%d",&mask)==1){
  fill(N,N+18,0);for(int i=1;i<=5;i++)toggle(0,i);
  int k=0;
  for(int i=1;i<=5;i++)for(int j=i+1;j<=5;j++,k++)if(mask>>k&1)toggle(i,j);
  for(leaf=0;leaf<=5;leaf++){
   for(int j=0;j<leaf;j++)toggle(6,7+j);
   for(iso=0;iso<=5;iso++){
    n=6+(leaf?leaf+1:0)+iso;
    if(n>=11)attach(1,0,0);
   }
   for(int j=0;j<leaf;j++)toggle(6,7+j);
  }
 }
 printf("m=7, Delta(F)=5: strict common-clique-filtered descriptions=%lld, H-free=%lld, H-saturated=%lld\n",generated,free_,hit);
}
'''
def atlas(h):
    return [g for g in nx.graph_atlas_g() if len(g)==h]

# Strict needs >=17 complement edges. Delta<=4 gives at most 3*4+4=16
# from one witness. Delta=6 forces its entire component inside N[x].
# For an edge xy at that vertex all three omissions are in N(x);
# retained x has degree two, leaving no room for a disjoint outside edge.
# Thus every vertex outside N[x] would be isolated.
# Delta=5: each of the five neighbors has <=1 neighbor outside N[x].
# When restoring xy at least two of the three omissions are in N(x).
# With two there, retained x has degree two, so all outside edges meet
# the third omission. With three there, retained x has degree one, so
# at most one outside edge survives. Thus the outside is a star + isolates.
with tempfile.TemporaryDirectory() as td:
    exe=str(pathlib.Path(td)/"test")
    subprocess.run(["c++","-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    data="".join(str(sum(1<<j for j,e in enumerate(combinations(range(5),2))
                         if g.has_edge(*e)))+"\n" for g in atlas(5))
    subprocess.run([exe],input=data,text=True,check=True)

# Defective spokes, t>=2, m>=7: derive NEW bounds, not the fully
# joined cutoffs. A reduced strict graph has minimum degree >=s+2:
# degree s forces universals. At degree s+1 the common-clique condition
# makes the complement on B=N(x) a star plus isolates. If nonempty,
# any isolate there belongs to all s-cliques when the star has >=2 edges,
# and likewise for a one-edge star. Such an isolate would be universal.
# The remaining noncomplete case B=K_s + K_1 cannot saturate an edge
# between its parts: the common neighborhood lies in {x} union U,
# U=V\N[x], x misses U, and U sees K_s, hence is P4-free.
# For complete B, all s+1 one-miss types in U occur. Different types
# are adjacent or have a common neighbor in U. Thus all one-miss
# vertices lie in one component. If b vertices see full B then
# e(U)>=|U|-1-b, giving e(G)>=C(s,2)+sm+m-2, enough for odd m>=7.
for h in (5,3):
    K=1<<h
    hist=Counter()
    for g in atlas(h):
        q=g.number_of_edges()
        N=[sum(1<<j for j in g[i]) for i in range(h)]
        w=[0]*K
        for u in range(1,K):
            i=(u&-u).bit_length()-1
            w[u]=max(w[u^(1<<i)],1+w[u&N[i]])
        def cap(a,b,i):
            if a>>i&1: return 99
            return max(w[a&N[i]],1+w[a&b&N[i]] if b>>i&1 else 0)
        ty=[]
        for a,b in combinations(range(1,K+1),2):
            pass
        for a in range(1,K):
            for b in range(a,K):
                ca=[cap(a,b,i) for i in range(h)]
                cb=[cap(b,a,i) for i in range(h)]
                # A nonedge to a different matching pair has all common
                # outside vertices in the exceptional set. Thus d_p<=w[A_p].
                da=min(a.bit_count()-1,w[a],*ca)
                db=min(b.bit_count()-1,w[b],*cb)
                ty.append((a.bit_count()+b.bit_count()-da-db,
                           [min(x,y) for x,y in zip(ca,cb)]))
        ty.sort()
        prices=np.array([v[0] for v in ty],dtype=np.int16)
        caps=np.array([v[1] for v in ty],dtype=np.int16)
        non=[(i,j,2+w[N[i]&N[j]]) for i,j in combinations(range(h),2)
             if not g.has_edge(i,j)]
        rows=[d for d in product(*(range(3+w[N[i]]) for i in range(h)))
              if all(max(d[i],d[j])<=v for i,j,v in non)]
        for p in range(0,len(rows),160):
            ds=np.array(rows[p:p+160],dtype=np.int16)
            ok=(caps[None,:,:]>=ds[:,None,:]).all(axis=2)
            cheapest=prices[ok.argmax(axis=1)]
            for d,c in zip(ds.tolist(),cheapest.tolist()):
                tmax=(sum(d)+(h+1)//2-q)//c
                if tmax>=2:hist[tmax]+=1
    print("defective spokes h=",h,"relaxed t-upper-bound histogram:",sorted(hist.items()))
```
