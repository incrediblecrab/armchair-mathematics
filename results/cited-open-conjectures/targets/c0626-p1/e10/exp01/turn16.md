```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Last dimension-six case: repeated origin, fiber sizes 4,5,5.
# Normalize a quartet in each fiber to have sum zero. Its triple sums
# P are then the negatives of its four points. Only the first quartet
# is reduced by the core symmetry S6; the other two are unrestricted.
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
constexpr int N=729,L=12;
struct Bits {uint64_t w[L]{};};
int ad[N][N],ng[N],v[N][6]; Bits H[4][N];
unsigned long long n4,n44,n45,n55,n554,hist[N+1];
inline void put(Bits& b,int x){b.w[x/64]|=1ULL<<(x%64);}
inline bool has(const Bits& b,int x){return (b.w[x/64]>>(x%64))&1;}
inline void meet(Bits& a,const Bits& b){for(int i=0;i<L;i++)a.w[i]&=b.w[i];}
std::vector<int> items(const Bits& a){
 std::vector<int> out;
 for(int i=0;i<L;i++){auto u=a.w[i];while(u){out.push_back(64*i+__builtin_ctzll(u));u&=u-1;}}
 return out;
}
bool canonical(int a,int b,int x){
 for(int i=0;i<6;i++)for(int j=0;j<i;j++)
  if(v[a][i]==v[a][j]&&v[b][i]==v[b][j]&&v[x][i]>v[x][j])return false;
 return true;
}
template<class F> void quads(const Bits& A,bool mark,F fn){
 auto w=items(A);int n=w.size();
 for(int i=0;i<n;i++){int x=w[i];if(mark&&!canonical(0,0,x))continue;
 for(int j=i+1;j<n;j++){int y=w[j];if(mark&&!canonical(x,0,y))continue;
 for(int k=j+1;k<n;k++){int z=w[k];if(mark&&!canonical(x,y,z))continue;
 int t=ng[ad[ad[x][y]][z]];
 if(t>z&&has(A,t)){int p[4]={x,y,z,t};fn(p);}
 }}}
}
std::vector<int> fifth(const int* p,const Bits& A){
 int t[6],n=0;for(int i=0;i<4;i++)for(int j=0;j<i;j++)t[n++]=ad[p[i]][p[j]];
 std::vector<int> out;
 for(int x:items(A)){
  int z=ad[x][t[0]];bool ok=true;
  for(int i=0;i<4;i++)if(z==ng[p[i]])ok=false;
  for(int i=1;i<6&&ok;i++)if(!has(A,ad[z][ng[t[i]]]))ok=false;
  if(ok)out.push_back(z);
 }
 return out;
}
std::vector<int> triples(const int* p,int z){
 std::vector<int> out(p,p+4);
 for(int i=0;i<4;i++)for(int j=0;j<i;j++)out.push_back(ad[z][ng[ad[p[i]][p[j]]]]);
 return out;
}
int main(){
 for(int x=0;x<N;x++){int t=x;for(int i=0;i<6;i++){v[x][i]=t%3;t/=3;}}
 for(int x=0;x<N;x++)for(int y=0;y<N;y++){
  int s=0;for(int j=5;j>=0;j--)s=3*s+(v[x][j]+v[y][j])%3;ad[x][y]=s;}
 for(int x=0;x<N;x++)ng[x]=ad[x][x];
 int ok[4][N];for(int k=1;k<=3;k++)for(int& x:ok[k])if(scanf("%d",&x)!=1)return 2;
 ok[1][0]=0;
 for(int k=1;k<=3;k++)for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(ok[k][ad[x][y]])put(H[k][x],y);
 quads(H[1][0],true,[&](int* p){
  ++n4;Bits D=H[1][0];for(int i=0;i<4;i++)meet(D,H[2][p[i]]);
  quads(D,false,[&](int* q){
   ++n44;for(int z:fifth(q,D)){
    ++n45;auto qt=triples(q,z);
    Bits E=H[1][0];for(int b:qt)meet(E,H[2][b]);
    for(int y:fifth(p,E)){
     ++n55;Bits F=E;for(int a:triples(p,y)){
      meet(F,H[2][a]);for(int b:qt)meet(F,H[3][ad[a][b]]);
     }
     ++hist[items(F).size()];quads(F,false,[&](int*){++n554;});
    }
   }
  });
 });
 printf("dimension 6 final profile: Q4=%llu Q44=%llu Q45=%llu Q55=%llu Q554=%llu third-reservoir sizes:",
        n4,n44,n45,n55,n554);
 for(int i=0;i<=N;i++)if(hist[i])printf(" %d:%llu",i,hist[i]);puts("");fflush(stdout);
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
inp=(C[[12,9,6]][:,neg]==0).astype(int).ravel()
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"fiber.cpp";exe=Path(td)/"fiber"
    path.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(path),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=" ".join(map(str,inp)),text=True,check=True)

# Rank seven: sample the early marked-prefix sieve separately from the
# 11-prefix search. For each exact DP reservoir impose the distinct-sums
# bound supplied by an affine-independent subset of the remaining cap.
from collections import Counter
p=3**np.arange(7)
V=(np.arange(2187)[:,None]//p%3).astype(np.int16)
add=np.zeros((2187,2187),dtype=np.int16)
for j in range(7):
    add+=(((V[:,j,None]+V[None,:,j])%3)*p[j]).astype(np.int16)
neg=add.diagonal().copy()
u=list(map(int,p))+[0]
U=V[u]
s=((occ@U)%3)@p
C=np.bincount(occ.sum(1)*2187+s,minlength=17*2187).reshape(17,2187)>0
base=np.ones(2187,dtype=bool)
for x,y in it.combinations(u,2):base[neg[add[x,y]]]=False
rng=np.random.default_rng(20261203)
from math import comb
depth=Counter(); fails=Counter(); best={}
for trial in range(512):
    D=C[:16].copy();B=base.copy();X=[]
    for k in range(12):
        depth[k]+=1
        m=14-k
        r=next(i+1 for i,c in enumerate((1,2,4,9,27)) if c>=m)
        hh=[2187-int(D[15-j].sum()) for j in range(m//2+1)]
        for j,h in enumerate(hh):
            bound=max(comb(r,t) for t in range(max(0,j-m+r),min(j,r)+1))
            if h<bound:fails[k,j]+=1;break
        else:
            if k not in best or hh[-1]>best[k][0]:best[k]=(hh[-1],X.copy())
            if k==11:
                A=np.flatnonzero(B&~D[14,neg])
                total=int(((2*U.sum(0)+V[X].sum(0))%3)@p)
                for a,b in it.combinations(A,2):
                    c=int(neg[add[total,add[a,b]]])
                    if c<=b or not B[c] or D[14,neg[c]]:continue
                    Z=set(u+X+[int(a),int(b),c])
                    if any(int(neg[add[g,h]]) in Z for g,h in it.combinations(Z,2)):continue
                    S=u+u+X+[int(a),int(b)]
                    F=np.zeros((16,2187),dtype=np.int64);F[0,0]=1
                    for z in S:F[1:]+=F[:-1,add[neg[z]]]
                    assert F[15,0]==0
                    print("COUNTEREXAMPLE length 29",S,"exact indexed count",int(F[15,0]),flush=True)
                    raise SystemExit
                break
            A=np.flatnonzero(B&~D[14,neg])
            if not len(A):break
            # Retain whichever of six random extensions leaves the most
            # holes in the next central layer, not merely the 14-layer.
            j=(m-1)//2
            def score(x):return np.count_nonzero(~(D[15-j]|D[14-j,add[neg[x]]]))
            x=int(max(rng.choice(A,min(len(A),6),replace=False),key=score))
            D[1:] |=D[:-1,add[neg[x]]]
            B[x]=False
            for y in set(u+X)-{x}:B[neg[add[x,y]]]=False
            if x in u:B[u]=False
            X.append(x);continue
        break
print("rank-seven sampled prefixes",dict(depth),"first failing layer counts",dict(sorted(fails.items())),
      "best central reservoirs and prefixes",best,flush=True)
```
