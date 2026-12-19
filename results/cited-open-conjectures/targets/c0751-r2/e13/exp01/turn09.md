```python
from itertools import combinations, permutations
from collections import Counter
import os, shutil, subprocess, tempfile
import sympy as sp

# Recover ALL eight marked eight-light patterns from turn 8. Keep the
# exceptional projected pair distinguished when reducing modulo S8.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
int ed[8][8],p[8],v[8];
array<int,14> hist;
set<array<int,14>> out;
vector<U> active[15];
void partitions(int k,int n){
 if(k==8){
  int size[8]={};
  U m=0;
  for(int i=0;i<8;i++){
   if(++size[v[i]]>6)return;
   for(int j=0;j<i;j++)if(v[i]==v[j])m|=1u<<ed[i][j];
  }
  if(__builtin_popcount(m)>=2)active[0].push_back(m);
  return;
 }
 for(int j=0;j<=n;j++){v[k]=j;partitions(k+1,max(n,j+1));}
}
bool covers(const vector<U>& a){
 U seen[28]={};
 for(U m:a)for(U s=m;s;s&=s-1)seen[__builtin_ctz(s)]|=m;
 for(U m:seen)if(m!=(1u<<28)-1)return false;
 return true;
}
void dfs(int d){
 if(d==14){
  auto h=hist;sort(h.begin()+1,h.end());out.insert(h);return;
 }
 for(int i=0;i<7;i++)if(p[i]<p[i+1])
 for(int j=i+2;j<7;j++)if(p[j]<p[j+1]){
  int e=ed[p[i]][p[i+1]],f=ed[p[j]][p[j+1]];
  hist[d]=28*min(e,f)+max(e,f);
  auto &a=active[d+1];a.clear();
  if(d==0)a=active[0];
  else{
   for(U m:active[d])if(((m>>e)^(m>>f))&1u)continue;else a.push_back(m);
   if(d>=5&&!covers(a))continue;
  }
  swap(p[i],p[i+1]);swap(p[j],p[j+1]);dfs(d+1);
  swap(p[i],p[i+1]);swap(p[j],p[j+1]);
 }
}
int main(){
 int k=0;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)ed[i][j]=ed[j][i]=k++;
 for(int i=0;i<8;i++)p[i]=i;
 partitions(1,1);dfs(0);
 for(auto h:out){for(int t:h)cout<<t<<" ";cout<<"\n";}
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"marked.cpp")
    with open(path,"w") as f:f.write(src)
    exe=os.path.join(td,"marked")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    text=subprocess.check_output([exe],text=True)
patterns={tuple(divmod(int(x),28) for x in line.split()) for line in text.splitlines()}
assert len(patterns)==8
E=list(combinations(range(8),2))
ei={e:i for i,e in enumerate(E)}
def orbit_on_list(h):
    orbit=set()
    for perm in permutations(range(8)):
        act=[ei[tuple(sorted((perm[i],perm[j])))] for i,j in E]
        mark=tuple(sorted((act[h[0][0]],act[h[0][1]])))
        if mark not in marks:continue
        pairs=sorted(tuple(sorted((act[i],act[j]))) for i,j in h[1:])
        t=(mark,*pairs)
        if t in patterns:orbit.add(t)
    return orbit
marks={h[0] for h in patterns}
todo=patterns.copy()
reps=[]
while todo:
    h=min(todo);o=orbit_on_list(h)
    assert h in o and o<=todo
    todo-=o;reps.append((h,len(o)))
print("Marked S8 classes on the eight full sweeps:",[n for h,n in reps],flush=True)

# Work DIRECTLY in 3D with p_0=0.  Write T_ijk=det(p_i,p_j,p_k).
# Each of the thirteen required parallel pairs (e,f) forces the seven
# linear equations det(e,f,p_k)=0.  No ratio variables, numerical roots,
# or assumption about the lengths/signs of the parallel vectors.
# Affine rank three means the resulting 35-vector T is nonzero.
T=list(combinations(range(1,8),3))
ti={v:i for i,v in enumerate(T)}
def signed(i,j,k):
    if not i or not j or not k or len({i,j,k})<3:return 0,0
    return ti[tuple(sorted((i,j,k)))],(-1)**((i>j)+(i>k)+(j>k))
def detrow(e,f,k):
    row=[0]*35
    for i,si in zip(E[e],(-1,1)):
        for j,sj in zip(E[f],(-1,1)):
            a,t=signed(i,j,k)
            row[a]+=t*si*sj
    return row
D={ (e,f):sp.Matrix([detrow(e,f,k) for k in range(1,8)])
    for e,f in combinations(range(28),2)}
def pv(B,v):
    a,t=signed(*v)
    return t*B[a]

for h,mult in reps:
    R=sp.Matrix.vstack(*(D[t] for t in h[1:]))
    ker=R.nullspace()
    print("labeled marked pattern",h,"multiplicity",mult,
          "rational trivector rank",35-len(ker),flush=True)
    if not ker:
        print("Excluded: every affine tetrahedron determinant is zero.",flush=True)
        continue
    L=sp.Matrix.hstack(*ker)
    bad=[t for t,A in D.items() if t not in h and (A*L).is_zero_matrix]
    if bad:
        print("Excluded: wrong projected colors forced spatially parallel;",
              "first edge pair",bad[0],"endpoints",[E[i] for i in bad[0]],flush=True)
        continue

    # Nullspace coordinates give disjoint projective charts by the FIRST
    # nonzero coefficient. Pluecker quadrics make T decomposable; for
    # rank three the seven det(e,f,p_k) vanish iff e and f are parallel.
    # This can also eliminate charts where a wrong parallelism is forced
    # only after the nonlinear equations are used.
    outcomes=Counter()
    for u in range(len(ker)):
        z=sp.symbols('z:'+str(len(ker)-u-1))
        B=L*sp.Matrix([0]*u+[1]+list(z))
        Q=set()
        for I in combinations(range(1,8),2):
            for J in combinations(range(1,8),4):
                q=sp.expand(sum((-1)**j*pv(B,(*I,x))*pv(B,J[:j]+J[j+1:])
                                for j,x in enumerate(J)))
                if q!=0:Q.add(q)
        if any(not q.free_symbols for q in Q):
            outcomes['inconsistent Pluecker chart']+=1
            continue
        if not z:
            outcomes['rational spatial light pattern, not full S']+=1
            print("normalized rational trivector",list(B),flush=True)
            continue
        G=sp.groebner(sorted(Q,key=sp.default_sort_key),*z,domain=sp.QQ,order='grevlex')
        if G.contains(sp.S.One):
            outcomes['inconsistent Pluecker chart']+=1
            continue
        def reduced(q):
            return G.reduce(sp.expand(q))[1]
        bad=next((t for t,A in D.items() if t not in h
                  and all(reduced(q)==0 for q in A*B)),None)
        if bad:
            outcomes['wrong parallelism on whole chart']+=1
            continue
        if G.is_zero_dimensional:
            # Over R the sum of squares vanishes precisely when all seven
            # determinants vanish. A nilpotent product therefore excludes
            # real points in the union of forbidden loci, even if no one
            # locus contains the entire chart.
            t=sp.S.One
            for key,A in D.items():
                if key in h:continue
                vals=[reduced(q) for q in A*B]
                q=reduced(sum(v*v for v in vals))
                t=reduced(t*q)
                if t==0:break
                t=sp.Poly(t,*z,domain=sp.QQ).monic().as_expr()
            # Zero at ANY stage is a certificate. A bounded number of
            # squarings can only miss exclusions, not create false ones.
            for _ in range(5):
                if t==0:break
                t=reduced(t*t)
                if t!=0:t=sp.Poly(t,*z,domain=sp.QQ).monic().as_expr()
            if t==0:
                outcomes['forbidden-locus product zero']+=1
                continue
        outcomes['not excluded by chart test']+=1
    print("disjoint projective chart outcomes",dict(outcomes),flush=True)
```
