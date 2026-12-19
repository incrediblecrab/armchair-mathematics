```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# The only unresolved dimension-six case is extra=0 with fibers (4,5,5).
# Enumerate the two fives as in the quartet test. Their triples constrain
# the four triple sums in the third fiber, independently of all offsets.
src=r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
constexpr int N=729,L=12;
struct Bits{uint64_t w[L]{};};
int ad[N][N],ng[N],root[N]; Bits H[4][N];
unsigned long long n4,n44,n45,n55,n554,hist[N+1];
inline void put(Bits& b,int x){b.w[x/64]|=1ULL<<(x%64);}
inline bool has(const Bits& b,int x){return (b.w[x/64]>>(x%64))&1;}
inline void meet(Bits& a,const Bits& b){for(int i=0;i<L;i++)a.w[i]&=b.w[i];}
std::vector<int> items(const Bits& a){
 std::vector<int> v;
 for(int i=0;i<L;i++){auto u=a.w[i];while(u){v.push_back(64*i+__builtin_ctzll(u));u&=u-1;}}
 return v;
}
std::vector<int> fifth(const int* p,const Bits& A,const std::vector<int>& vals){
 int t[6],n=0;
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)t[n++]=ad[p[i]][p[j]];
 std::vector<int> out;
 for(int x:vals){
    int z=ad[x][t[0]];bool ok=true;
    for(int i=0;i<4;i++)if(z==ng[p[i]])ok=false;
    for(int i=1;i<6&&ok;i++)if(!has(A,ad[z][ng[t[i]]]))ok=false;
    if(ok)out.push_back(z);
 }
 return out;
}
std::vector<int> triples(const int* p,int z){
 std::vector<int> v(p,p+4);
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)v.push_back(ad[z][ng[ad[p[i]][p[j]]]]);
 return v;
}
template<class F> void quads(const Bits& A,bool mark,F fn){
 auto v=items(A);int n=int(v.size());
 for(int i=0;i<n;i++)if(!mark||root[v[i]])for(int j=i+1;j<n;j++)
 for(int k=j+1;k<n;k++){
    int t=ng[ad[ad[v[i]][v[j]]][v[k]]];
    if(t>v[k]&&has(A,t)){int p[4]={v[i],v[j],v[k],t};fn(p);}
 }
}
int main(){
 for(int x=0;x<N;x++)for(int y=0;y<N;y++){
    int a=x,b=y,s=0;for(int p=1;p<N;p*=3){s+=(a%3+b%3)%3*p;a/=3;b/=3;}ad[x][y]=s;
 }
 for(int x=0;x<N;x++)ng[x]=ad[x][x];
 int ok[4][N];
 for(int k=1;k<=3;k++)for(int& x:ok[k])if(scanf("%d",&x)!=1)return 2;
 for(int& x:root)if(scanf("%d",&x)!=1)return 2;
 ok[1][0]=0;
 for(int k=1;k<=3;k++)for(int x=0;x<N;x++)for(int y=0;y<N;y++)
   if(ok[k][ad[x][y]])put(H[k][x],y);
 quads(H[1][0],true,[&](int* p){
    ++n4;Bits D=H[1][0];for(int i=0;i<4;i++)meet(D,H[2][p[i]]);
    auto dv=items(D);
    quads(D,false,[&](int* q){
        ++n44;
        for(int z:fifth(q,D,dv)){
            ++n45;auto qt=triples(q,z);
            Bits E=H[1][0];for(int b:qt)meet(E,H[2][b]);
            for(int y:fifth(p,E,items(E))){
                ++n55;auto pt=triples(p,y);
                Bits F=E;
                for(int a:pt){
                    meet(F,H[2][a]);
                    for(int b:qt)meet(F,H[3][ad[a][b]]);
                }
                ++hist[items(F).size()];
                quads(F,false,[&](int*){++n554;});
            }
        }
    });
 });
 printf("Q4=%llu Q44=%llu Q45=%llu Q55=%llu Q554=%llu third-reservoir-hist:",n4,n44,n45,n55,n554);
 for(int i=0;i<=N;i++)if(hist[i])printf(" %d:%llu",i,hist[i]);puts("");
}
'''
p=3**np.arange(6)
V=(np.arange(729)[:,None]//p%3).astype(np.int16)
occ=np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
U=V[list(p)+[0,0]]
s=((occ@U)%3)@p
C=np.zeros((17,729),dtype=np.int64)
np.add.at(C,(occ.sum(1),s),2**(occ==1).sum(1))
neg=((-V)%3)@p
# Core has a marked repeated origin, so its linear part just permutes six axes.
root=np.all(V[:,:-1]>=V[:,1:],axis=1)
assert int(root.sum())==28
inp=np.r_[(C[[12,9,6]][:,neg]==0).ravel(),root].astype(int)
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"fiber.cpp";exe=Path(td)/"fiber"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=" ".join(map(str,inp)),text=True,check=True)

# Probe exactly the rank-seven prefix/completion search. Use eight barycentric
# coordinates; the completion multiplicity in the doubled simplex is uniquely
# determined mod 3 in each coordinate, and weighted by 2 per one used.
# Randomness selects branches only: every extension test and terminal count
# is exact. Bias branches toward large future extension reservoirs.
rng=np.random.default_rng(20261203)
p=3**np.arange(7)
V=(np.arange(2187)[:,None]//p%3).astype(np.int16)
q=len(V)
add=np.zeros((q,q),dtype=np.int16)
for k in range(7):
    add+=(((V[:,k,None]+V[None,:,k])%3)*p[k]).astype(np.int16)
neg=add.diagonal().copy()
u=list(map(int,p))+[0]
U=V[u]
s=((occ@U)%3)@p
C=np.zeros((17,q),dtype=np.int64)
np.add.at(C,(occ.sum(1),s),2**(occ==1).sum(1))
base=np.ones(q,dtype=bool)
for a,b in it.combinations(u,2):base[neg[add[a,b]]]=False

# The Boolean rows encode all sums from core+prefix, independently of the
# parity of their indexed multiplicities. Translation lookup is precomputed.
D0=C[:16]>0
def push(D,x):
    E=D.copy()
    E[1:] |= D[:-1,add[neg[x]]]
    return E
def newcap(B,X,x):
    A=B.copy()
    A[x]=False
    for y in set(u).union(X)-{x}:A[neg[add[x,y]]]=False
    # In an avoider at most one core vertex can be a singleton, since two
    # disjoint triples force a 15-zero. Don't impede the exact terminal test.
    if x in u:A[u]=False
    return A
def finishes(X,D,B):
    candidates=np.flatnonzero(B&~D[14,neg])
    t=int((((2*U.sum(0)+V[X].sum(0))%3)@p))
    for j,a in enumerate(candidates):
        for b in candidates[j+1:]:
            c=int(neg[add[t,add[a,b]]])
            if c<=b or not B[c] or D[14,neg[c]]:continue
            if len(set(u)&set(X+[int(a),int(b),c]))>1:continue
            T=u+u+X+[int(a),int(b),c]
            Z=set(T)
            if any(int(neg[add[g,h]]) in Z for g,h in it.combinations(Z,2)):continue
            F=np.zeros((16,q),dtype=np.int64);F[0,0]=1
            for z in T:F[1:]+=F[:-1,add[neg[z]]]
            assert F[15,0]==0
            S=T[:-1]
            F[:]=0;F[0,0]=1
            for z in S:F[1:]+=F[:-1,add[neg[z]]]
            assert F[15,0]==0
            print("COUNTEREXAMPLE trit labels length 29",S,"indexed count",int(F[15,0]),flush=True)
            return True
    return False
from collections import Counter
depth=Counter(); checks=Counter(); maxext=Counter(); example=None;hit=False
for run in range(96):
    B=base.copy();D=D0.copy();X=[]
    for j in range(12):
        A=np.flatnonzero(B & ~D[14,neg])
        depth[j]+=1;maxext[j]=max(maxext[j],len(A))
        if j==11:
            checks[len(A)]+=1
            if example is None:example=(X.copy(),len(A))
            hit=finishes(X,D,B)
            break
        if not len(A):break
        pool=rng.choice(A,min(len(A),10 if j>=2 else 1),replace=False)
        best=None
        for xv in pool:
            x=int(xv)
            E=push(D,x); G=newcap(B,X,x)
            score=int(np.count_nonzero(G & ~E[14,neg]))
            if best is None or score>best[0]:best=(score,x,E,G)
        _,x,D,B=best;X.append(x)
    if hit:break
print("rank-seven sampled prefixes by depth",dict(sorted(depth.items())),
      "largest extension reservoirs",dict(sorted(maxext.items())),
      "exact completion trials by cap-compatible reservoir size",dict(checks),
      "first 11-prefix",example,flush=True)
```
