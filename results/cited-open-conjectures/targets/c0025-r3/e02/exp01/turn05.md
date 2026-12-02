```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
from sympy import Matrix

# Recover individual missing unipotent G-classes, without GAP.
# In U = B(F2), use one bit per positive root, in increasing
# (height, doubled Euclidean coordinates) order, multiplying left to right.
S = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
R = set(product((-1,1), repeat=4))
for d in (1,2):
    for js in combinations(range(4),d):
        for signs in product((-2,2), repeat=d):
            r = [0]*4
            for j,s in zip(js,signs):
                r[j] = s
            R.add(tuple(r))
R = sorted(R)
ri = {r:i for i,r in enumerate(R)}
M = Matrix.hstack(*(Matrix(r) for r in S)).inv()
height = {r:sum(M*Matrix(r)) for r in R}
P = sorted((r for r in R if height[r]>0),key=lambda r:(height[r],r))
assert len(P)==24
def co(r):
    return Matrix([8*v//sum(x*x for x in r) for v in r])
CB = Matrix.hstack(*(co(a) for a in S))
def shift(b,a,k):
    return tuple(x+k*y for x,y in zip(b,a))
def root(a):
    ah = CB.inv()*co(a)
    h = sum((int(x)%2)<<(48+j) for j,x in enumerate(ah))
    out = []
    for i,b in enumerate(R):
        v = 1<<i
        if b==tuple(-x for x in a):
            v ^= h ^ (1<<ri[a])
        elif b!=a:
            t = 0
            while shift(b,a,-t-1) in ri:
                t += 1
            j = 1
            while shift(b,a,j) in ri:
                if comb(t+j,j)%2:
                    v ^= 1<<ri[shift(b,a,j)]
                j += 1
        out.append(v)
    for i in range(4):
        out.append((1<<(48+i)) ^ ((int(Matrix(a).dot(CB[:,i])/4)%2)<<ri[a]))
    return tuple(out)
def apply(m,x):
    y = 0
    while x:
        b = x&-x
        y ^= m[b.bit_length()-1]
        x ^= b
    return y
def mm(a,b):
    return tuple(apply(a,v) for v in b)
A = [root(r) for r in P]
simple = [P.index(s) for s in S]
ns = [mm(A[i],mm(root(tuple(-v for v in P[i])),A[i])) for i in simple]

# Certify a small generating set of U by exact Chevalley commutators.
words = {a:(i,) for i,a in enumerate(A)}
for i,a in enumerate(A):
    for j,b in enumerate(A):
        if i!=j:
            words[mm(a,b)] = (i,j)
rels = [(i,j,words[k]) for i in range(24) for j in range(i)
        if (k:=mm(mm(A[i],A[j]),mm(A[i],A[j]))) in words]
gens = simple[:]
while True:
    known = set(gens)
    while True:
        old = len(known)
        for i,j,word in rels:
            diff = set(word)-known
            if i in known and j in known and len(diff)==1:
                known.update(diff)
        if len(known)==old:
            break
    if len(known)==24:
        break
    gens.append(min(set(range(24))-known))
print("U generators (0-based):",gens,flush=True)

# For each Weyl element record U intersect wUw^-1 as a root mask.
refs = []
for a in S:
    refs.append([ri[shift(b,a,-int(Matrix(b).dot(co(a))/4))] for b in R])
idw = tuple(range(48))
W = {idw}
stack = [idw]
while stack:
    w = stack.pop()
    for s in refs:
        t = tuple(s[i] for i in w)
        if t not in W:
            W.add(t)
            stack.append(t)
masks = [sum(1<<j for j,r in enumerate(P) if height[R[w[ri[r]]]]>0) for w in W]
assert len(set(masks))==len(W)==1152
bmask = sum(1<<j for j,r in enumerate(P) if all(x%2==0 for x in r))

# Join U-conjugacies and the simple-reflection conjugacies that stay in U.
# Bruhat decomposition and a reduced expression for w guarantee these
# edges give *exactly* G-conjugacy on U. A vector with free U-orbit is
# used only as a fast exact encoding; injectivity is checked exhaustively.
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <random>
#include <vector>
using namespace std;
using u64=uint64_t;
const int N=1<<24, D=1024, L=2*N;
u64 tab[28][7][256];
inline u64 act(int s,u64 v){
 auto &p=tab[s];
 return p[0][v&255]^p[1][(v>>8)&255]^p[2][(v>>16)&255]^p[3][(v>>24)&255]
       ^p[4][(v>>32)&255]^p[5][(v>>40)&255]^p[6][v>>48];
}
vector<int> par(N,-1);
inline int rep(int i){
 while(par[i]>=0){int j=par[i]; if(par[j]>=0)par[i]=par[j]; i=j;}return i;
}
inline void join(int i,int j){
 i=rep(i);j=rep(j);if(i==j)return;
 if(par[j]<par[i])swap(i,j);par[i]+=par[j];par[j]=i;
}
inline int hashpos(u64 v){
 v^=v>>27; v*=0x3c79ac492ba7b653ULL; v^=v>>33;return int(v&(L-1));
}
int main(){
 ios::sync_with_stdio(false);
 for(int m=0;m<28;m++){
   u64 col[56]={};for(int j=0;j<52;j++)cin>>col[j];
   for(int j=0;j<7;j++)for(int k=1;k<256;k++)
     tab[m][j][k]=tab[m][j][k&(k-1)]^col[8*j+__builtin_ctz(k)];
 }
 int ng,bmask;cin>>ng>>bmask;
 vector<pair<int,int>> ops;
 for(int i=0,s;i<ng;i++){cin>>s;ops.push_back({s,0});}
 for(int i=0,s;i<4;i++){cin>>s;ops.push_back({24+i,1<<s});}
 vector<int> wm(1152);for(auto &v:wm)cin>>v;
 mt19937_64 rng(20261202);
 {
  vector<u64> V(N);vector<int> dict(L);
  u64 v0;bool ok=false;
  for(int tr=0;tr<80&&!ok;tr++){
    fill(dict.begin(),dict.end(),0);
    V[0]=v0=rng()&((1ULL<<52)-1);ok=true;
    for(int k=0;k<N;k++){
      if(k)V[k]=act(__builtin_ctz(k),V[k&(k-1)]);
      auto v=V[k];int h=hashpos(v);
      while(dict[h]&&V[dict[h]-1]!=v)h=(h+1)&(L-1);
      if(dict[h]){ok=false;break;}dict[h]=k+1;
    }
  }
  if(!ok){cerr<<"no free encoding\n";return 1;}
  cout<<"free U-orbit vector "<<v0<<"\n";
  vector<u64> head(N/D);
  for(auto [s,ban]:ops){
    head[0]=act(s,v0);
    for(int j=1;j<N/D;j++)
      head[j]=act(10+__builtin_ctz(j),head[j&(j-1)]);
    for(int j=0;j<N/D;j++){
      int off=j*D;if(off&ban)continue;
      u64 b[D];b[0]=head[j];
      for(int k=0;k<D;k++){
        if(k&ban)continue;
        if(k)b[k]=act(__builtin_ctz(k),b[k&(k-1)]);
        auto v=act(s,b[k]);int h=hashpos(v);
        while(dict[h]&&V[dict[h]-1]!=v)h=(h+1)&(L-1);
        if(!dict[h]){cerr<<"conjugation left the indicated subgroup\n";return 2;}
        if(off+k<dict[h]-1)join(off+k,dict[h]-1);
      }
    }
  }
 }
 // For K a G-class, a=|K intersect U|. Summing fixed flags over K
 // intersect U in the Bruhat cells gives a^2*|C_G(x)|/|U|=sum t(x).
 vector<uint32_t> t(N);
 for(int w:wm)t[w]+=1U<<(24-__builtin_popcount(unsigned(w)));
 for(int i=1;i<N;i*=2)for(int j=0;j<N;j+=2*i)
    for(int k=j;k<j+i;k++)t[k]+=t[k+i];
 if(t[0]!=197358525)return 3;
 struct Rec {int a=0, mask=-1; u64 sum=0; bool hit=false;};
 map<int,Rec> rows;
 for(int k=0;k<N;k++){
    auto &r=rows[rep(k)];if(!r.a)r.mask=k;
    r.a++;r.sum+=t[k];if(!(k&~bmask))r.hit=true;
 }
 for(auto [i,r]:rows){
    __int128 z=(__int128)N*r.sum;u64 d=(u64)r.a*r.a;
    if(z%d){cerr<<"nonintegral centralizer\n";return 4;}
    cout<<"CLASS "<<r.mask<<" "<<r.a<<" "<<(u64)(z/d)<<" "<<r.hit<<"\n";
 }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("C++ compiler unavailable; turn 4 still certifies the exact delta.")
else:
    inp = [*(v for m in A+ns for v in m),len(gens),bmask,*gens,*simple,*masks]
    with TemporaryDirectory() as tmp:
        path = Path(tmp)
        (path/"count.cpp").write_text(src)
        subprocess.run([compiler,"-O3","-std=c++17",str(path/"count.cpp"),
                        "-o",str(path/"count")],check=True)
        p = subprocess.run([str(path/"count")],input=" ".join(map(str,inp)),
                           text=True,capture_output=True,timeout=265)
    print(p.stdout,p.stderr)
    p.check_returncode()
    rows = [tuple(map(int,l.split()[1:])) for l in p.stdout.splitlines()
            if l.startswith("CLASS ")]
    G=3311126603366400
    assert sum(a for m,a,c,h in rows)==2**24
    assert sum(Q(1,c) for m,a,c,h in rows)==Q(2**48,G)
    assert all(G%c==0 for m,a,c,h in rows)
    zu = [(hex(m),c) for m,a,c,h in rows if not h]
    print("Missing pure unipotent classes (positive-root mask, cG):",zu)
    print("Ordered positive roots:",P)
    # Odd parts 7,9,13,21 absent from H: their centralizers are
    # 7 x GL3(2), 9 x SL2(2), 13, 21, respectively. The other
    # 7-class also misses its regular-unipotent (order 28) product.
    # For 3, distinguish the two dual 3 x Sp6(2) centralizers and
    # the centralizer of type 2A2 x 2A2. Check against turn 4.
    mixed = {
      "7 missing":[1176,56,28], "7 met":[28], "9 missing":[54,18],
      "13":[13], "21 missing":[21],
      "3 (dual of full 3 x Sp6 centralizer in H)":[384,1152,48,48],
      "3 (unitary A2 x A2)":[864,96,48,48,48]}
    total=sum(Q(1,c) for m,c in zu)
    print("Pure unipotent zero mass:",total)
    for name,cs in mixed.items():
        v=sum(Q(1,c) for c in cs)
        print(name,cs,v)
        total+=v
    print("Zero-centralizer sum, independent stabilizer result, difference:",
          total,Q(33517013,70447104),total-Q(33517013,70447104))
```
