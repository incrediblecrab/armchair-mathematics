```python
from itertools import permutations
from collections import Counter
import os, shutil, subprocess, tempfile

# Couple the coloring INSIDE a four-level plane to the coloring OUTSIDE it.
# Order the four levels by height. Every transverse slope vector is a weighted
# average of slopes across consecutive gaps, via any intermediate sites.
# A vertex of the slope hull can therefore only come from a consecutive gap:
# otherwise an intermediate site would be collinear with its two endpoints.
# For a generic tangential functional, each of the three gaps has a unique
# maximizing edge. Two of these three edges must be mates, and likewise for
# the minimizing edges. These mates cannot change as the functional rotates.
#
# For each height order exhaust simultaneous two-swap sweeps within the
# levels, enforcing a consistent partial coloring of the transverse edges.
# No restriction is put on the spacings of the levels. A returned path is
# only a combinatorial survivor. A node limit produces UNKNOWN, not exclusion.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
using namespace std;

using A=array<int,4>;
struct Pair {int a,b;};
constexpr long long LIMIT=20000000;
int edgeid[12][12],endpoint[66],offs[5],p[12],mate[66];
int hist_i[12],hist_j[12],sol_i[12],sol_j[12],solutionDepth,lastMate[66];
long long nodes,terminals;
bool cutoff;
A size4;

bool compat(int e,int f){
 return !(endpoint[e]&endpoint[f]) &&
        (mate[e]<0||mate[e]==f) && (mate[f]<0||mate[f]==e);
}
bool dfs(int depth);
bool extremum(int side,int depth){
 if(side==2){
  int mv[12],k=0;
  for(int l=0;l<4;l++)for(int i=offs[l];i+1<offs[l+1];i++)
   if(p[i]<p[i+1])mv[k++]=i;
  if(!k){
   terminals++;
   copy(mate,mate+66,lastMate);
   copy(hist_i,hist_i+depth,sol_i);copy(hist_j,hist_j+depth,sol_j);
   solutionDepth=depth;
   return true;
  }
  for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){
   int i=mv[a],j=mv[b]; if(j==i+1)continue;
   hist_i[depth]=i;hist_j[depth]=j;
   swap(p[i],p[i+1]);swap(p[j],p[j+1]);
   bool ok=dfs(depth+1);
   swap(p[i],p[i+1]);swap(p[j],p[j+1]);
   if(ok)return true;
   if(cutoff)return false;
  }
  return false;
 }
 int g[3];
 for(int i=0;i<3;i++){
  int a=side ? offs[i+1]-1 : offs[i];
  int b=side ? offs[i+1] : offs[i+2]-1;
  g[i]=edgeid[p[a]][p[b]];
 }
 // If two candidates already have the same vector, a different pair
 // cannot win: with three gaps a different winning pair would have
 // to use one of those edges as a member of a second color.
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)
  if(mate[g[i]]==g[j])return extremum(side+1,depth);
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
  int e=g[i],f=g[j];
  if(!compat(e,f))continue;
  mate[e]=f;mate[f]=e;
  bool ok=extremum(side+1,depth);
  mate[e]=mate[f]=-1;
  if(ok)return true;
  if(cutoff)return false;
 }
 return false;
}
bool dfs(int depth){
 if(++nodes>LIMIT){cutoff=true;return false;}
 return extremum(0,depth);
}
int main(){
 int k=0;
 for(int i=0;i<12;i++)for(int j=i+1;j<12;j++){
  edgeid[i][j]=edgeid[j][i]=k;
  endpoint[k++]=(1<<i)|(1<<j);
 }
 while(cin>>size4[0]>>size4[1]>>size4[2]>>size4[3]){
  for(int i=0;i<4;i++)offs[i+1]=offs[i]+size4[i];
  for(int i=0;i<12;i++)p[i]=i;
  fill(mate,mate+66,-1);nodes=terminals=0;cutoff=false;
  bool ok=dfs(0);
  for(int s:size4)cout<<s;
  cout<<" "<<(ok?"survives":cutoff?"unknown":"excluded")<<" "<<nodes;
  if(ok){
   cout<<" swaps";
   for(int i=0;i<solutionDepth;i++)cout<<" "<<sol_i[i]<<","<<sol_j[i];
   cout<<" transverse";
   for(int e=0;e<66;e++)if(lastMate[e]>e)cout<<" "<<e<<","<<lastMate[e];
  }
  cout<<"\n";
 }
}
'''
# Include all size types with even intraplane edge count, max component
# at most six (as obtained in turn 3), not only the orders surviving
# that turn. Only reverse the full height order, not arbitrary levels.
from itertools import product, combinations
orders=[s for s in product(range(1,7),repeat=4)
        if sum(s)==12 and s<=s[::-1] and sum(k*(k-1)//2 for k in s)%2==0]
cc=shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"extrema.cpp")
    with open(path,"w") as f: f.write(src)
    exe=os.path.join(td,"extrema")
    subprocess.run([cc,"-std=c++17","-O3",path,"-o",exe],check=True)
    data="".join(" ".join(map(str,s))+"\n" for s in orders)
    res=subprocess.run([exe],input=data,text=True,capture_output=True,check=True)
stats=Counter()
examples={}
for s,line in zip(orders,res.stdout.splitlines(),strict=True):
    word,status,n,*cert=line.split()
    assert word==''.join(map(str,s))
    stats[tuple(sorted(s)),status]+=1
    print(word,status,n)
    if status=="survives":
        # Replay the witness without trusting the search implementation.
        mid=cert.index("transverse")
        swaps=[tuple(map(int,x.split(","))) for x in cert[1:mid]]
        pairs=[tuple(map(int,x.split(","))) for x in cert[mid+1:]]
        E=list(combinations(range(12),2)); M={}
        for i,j in pairs:
            assert not set(E[i])&set(E[j]) and i not in M and j not in M
            M[i]=j;M[j]=i
        o=[0]
        for x in s:o.append(o[-1]+x)
        p=list(range(12))
        for t in range(len(swaps)+1):
            for side in (0,1):
                g=[E.index(tuple(sorted((p[o[i+1]-1 if side else o[i]],
                                        p[o[i+1] if side else o[i+2]-1]))))
                   for i in range(3)]
                assert sum(M.get(a)==b for a,b in combinations(g,2))==1
            if t==len(swaps): break
            i,j=swaps[t]
            assert j>i+1 and all(k+1 not in o and p[k]<p[k+1] for k in (i,j))
            for k in (i,j):p[k],p[k+1]=p[k+1],p[k]
        assert all(p[a:b]==list(reversed(range(a,b))) for a,b in zip(o,o[1:]))
        examples.setdefault(tuple(sorted(s)),line)
print("By unordered size type and status:",sorted(stats.items()))
print("First replayed witness per surviving type (lexicographic K12 edge IDs):")
for line in examples.values(): print(line)
```
