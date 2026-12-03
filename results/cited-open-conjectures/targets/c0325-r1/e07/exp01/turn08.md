```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
import subprocess, tempfile
from pathlib import Path

# Rebuild the 222 order patterns in case 1. Exactly one blue is at
# infinity, in a direction of slope s different from 0, 1, infinity.
cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using V=vector<int>;
struct P{int x,y;};
int K,e,f,p;V D,M,X,Y;
P pt[85];int idx[9][9],N,can[85][85],side[85][85][8],cache[85][85][85];
int sign(int t){return (t>0)-(t<0);}
int step(int a,int b,int i){return (i<a)-(i<b);}
int det(P a,P b,P c){
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++)for(int j=i;j<K-1;j++){
  int z=step(a.x,c.x,i)*step(b.y,c.y,j)-step(a.y,c.y,i)*step(b.x,c.x,j);
  if(i!=j)z+=step(a.x,c.x,j)*step(b.y,c.y,i)-step(a.y,c.y,j)*step(b.x,c.x,i);
  pos|=z>0;neg|=z<0;
 }
 return pos==neg?0:pos?1:-1;
}
bool local(int*G,int h){
 int P=G[h],ds[8],who[8],len=0,ab[8][8][8]{};
 for(int j=0;j<8;j++){
  int q=G[j];if(pt[q].x!=pt[P].x&&pt[q].y!=pt[P].y){ds[len]=can[P][q];who[len++]=q;}
 }
 for(int i=0;i<len;i++)for(int j=i+1;j<len;j++){
  int b=who[i],c=who[j];int&z=cache[P][b][c];
  if(z==2)z=det(pt[b],pt[c],pt[P]);
  for(int v=0;v<=7;v++)if(ds[i]>>v&1)for(int w=0;w<=7;w++)if(ds[j]>>w&1){
   int t=sign(w-v)*sign(pt[P].y-pt[P].x)*side[P][b][v]*side[P][c][w];
   if(!z||t==z){ab[i][j][v]|=1<<w;ab[j][i][w]|=1<<v;}
  }
 }
 auto dfs=[&](auto&&self,int used)->bool{
  if(__builtin_popcount((unsigned)used)==len)return true;
  int i=-1;
  for(int j=0;j<len;j++)if(!(used>>j&1)&&(i<0||__builtin_popcount((unsigned)ds[j])<__builtin_popcount((unsigned)ds[i])))i=j;
  for(int b=ds[i];b;b&=b-1){int v=__builtin_ctz((unsigned)b);
   int sv[8];copy(ds,ds+len,sv);bool ok=true;
   for(int j=0;j<len;j++)if(j!=i&&!(used>>j&1))if(!(ds[j]&=ab[i][j][v]))ok=false;
   if(ok&&self(self,used|(1<<i)))return true;
   copy(sv,sv+len,ds);
  }
  return false;
 };
 return dfs(dfs,0);
}
void run(){
 N=0;for(int x=0;x<K;x++)for(int y=0;y<K;y++)if(x!=y&&x!=p&&y!=p&&x!=f&&y!=e){idx[x][y]=N;pt[N++]={x,y};}
 // e=f is allowed: include that level in both coordinate sets.
 if(e==f){N=0;for(int x=0;x<K;x++)for(int y=0;y<K;y++)if(x!=y&&x!=p&&y!=p){idx[x][y]=N;pt[N++]={x,y};}}
 for(int a=0;a<N;a++)for(int b=0;b<N;b++){
  fill(cache[a][b],cache[a][b]+N,2);can[a][b]=0;
  P A=pt[a],B=pt[b];if(A.x==B.x||A.y==B.y)continue;
  for(int i=0;i<7;i++){int d=M[i];
   if(d==A.x||d==A.y||d==B.x||d==B.y)continue;
   if(!det(A,B,{d,d})){can[a][b]|=1<<i;side[a][b][i]=sign(B.x-A.x)*sign(d-A.x);}
  }
  bool pos=false,neg=false;
  for(int j=0;j<K-1;j++){int t=step(B.y,A.y,j)-step(B.x,A.x,j);pos|=t>0;neg|=t<0;}
  if(pos==neg){can[a][b]|=128;side[a][b][7]=sign(B.x-A.x);}
 }
 X=D;Y=D;X.insert(X.end(),2,e);Y.insert(Y.end(),2,f);sort(X.begin(),X.end());sort(Y.begin(),Y.end());
 do{
  int G[8];bool ok=true;
  for(int i=0;i<8;i++){
   if(X[i]==Y[i]||(X[i]==e&&Y[i]==f)||(i&&Y[i]==Y[i-1]&&X[i]<=X[i-1])){ok=false;break;}
   G[i]=idx[X[i]][Y[i]];
   for(int j=0;j<i;j++)if(X[i]!=X[j]&&Y[i]!=Y[j]&&!can[G[i]][G[j]]){ok=false;break;}
   if(!ok)break;
  }
  if(!ok)continue;
  for(int i=0;i<8&&ok;i++)ok=local(G,i);
  if(ok){printf("%d %d %d %d",K,p,e,f);for(int i=0;i<8;i++)printf(" %d %d",X[i],Y[i]);puts("");}
 }while(next_permutation(X.begin(),X.end()));
}
int main(){
 for(K=8;K<=9;K++)for(e=0;e<K;e++)for(f=0;f<K;f++)if((K==8)==(e==f)){
  M.clear();for(int i=0;i<K;i++)if(i!=e&&i!=f)M.push_back(i);assert(M.size()==7);
  for(int i=0;i<7;i++){D=M;p=D[i];D.erase(D.begin()+i);run();}
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    src=Path(d)/'p.cpp';exe=Path(d)/'p'
    src.write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    records=subprocess.check_output([str(exe)],text=True).splitlines()
assert len(records)==222,len(records)

def canonical(K,p,e,f,B):
    candidates=[]
    for rev in (0,1):
        cv=lambda x:K-1-x if rev else x
        for tr in (0,1):
            P=tuple(sorted((cv(y),cv(x)) if tr else (cv(x),cv(y)) for x,y in B))
            candidates.append((K,cv(p),cv(f if tr else e),cv(e if tr else f),P))
    return min(candidates)

orbits=Counter()
for row in records:
    K,p,e,f,*v=map(int,row.split())
    orbits[canonical(K,p,e,f,tuple(zip(v[::2],v[1::2])))]+=1

def sg(t):return (t>0)-(t<0)
def diff(a,b,i):return int(i<a)-int(i<b)
@lru_cache(None)
def options(K,M,A,B):
    x,y=A;u,v=B
    if x==u or y==v:return ()
    ans=[]
    for d in M:
        if d in (x,y,u,v):continue
        c=set()
        for i in range(K-1):
            for j in range(i,K-1):
                def z(i,j):
                    return diff(x,d,i)*diff(v,d,j)-diff(y,d,i)*diff(u,d,j)
                c.add(sg(z(i,j)+(z(j,i) if i!=j else 0)))
        if c=={0} or {-1,1}<=c:ans.append(d)
    c={sg(diff(x,u,i)-diff(y,v,i)) for i in range(K-1)}
    if c=={0} or {-1,1}<=c:ans.append(K)
    return tuple(ans)

# d_i is the diagonal intercept of the line from finite blue i to the
# blue at infinity.  It must be one of the seven marks, including p.
# At both ends of a finite pair AB with diagonal owner v,
# sign(d_A-d_B) = sign(lambda)*sign(d_A-v):
# det(B-A,(1,s))=(1-s)(d_A-d_B), where B-A=lambda*(O_v-A).
def assignments(K,p,e,f,B,mode):
    M=tuple(i for i in range(K) if i not in (e,f))
    # modes: s<0, 0<s<1, 1<s.
    ss=(-1,1,1)[mode]; os=(1,1,-1)[mode]
    dom=[tuple(d for d in M if d not in (x,y) and
               sg(d-y)*sg(d-x)==ss and sg(y-x)*sg(d-x)==os)
         for x,y in B]
    if not all(dom):return
    def allowed(i,j,a,b):
        x,y=B[i];u,v=B[j]
        if x==u:return sg(a-b)==sg(y-v)*os
        if y==v:return sg(a-b)==-ss*sg(x-u)*os
        C=options(K,M,B[i],B[j])
        if a==b:return a in C
        for w in C:
            l=sg(u-x)*(1 if w==K else sg(w-x))
            r=sg(u-x)*(1 if w==K else sg(w-u))
            if l*sg(a-w)==r*sg(b-w)==sg(a-b):return True
        return False
    ok={(i,j,a,b) for i in range(8) for j in range(8) if i!=j
        for a in dom[i] for b in dom[j] if allowed(i,j,a,b)}
    def rec(remaining,D):
        if not remaining:
            yield tuple(ds[0] for ds in D);return
        i=min(remaining,key=lambda q:len(D[q]))
        tail=remaining-{i}
        for a in D[i]:
            T=D[:];T[i]=(a,)
            for j in tail:T[j]=tuple(b for b in D[j] if (i,j,a,b) in ok)
            if all(T):yield from rec(tail,T)
    yield from rec(set(range(8)),dom)

# Additional rigorous infeasibility certificate for the projection equations.
# In each slope regime one of x,y,d is a convex combination of the other
# two with the SAME positive weights. Relax to two independent positive
# vectors of gaps. An integer row multiplier with nonnegative, nonzero
# product with this matrix certifies that not even the relaxation exists.
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
def gap_rows(K,B,D,mode):
    rows=[]
    for (x,y),d in zip(B,D):
        l,m,r=((x,d,y),(d,y,x),(d,x,y))[mode]
        rows.append([diff(l,m,k) for k in range(K-1)]+
                    [diff(r,m,k) for k in range(K-1)])
    return np.array(rows,dtype=np.int64)
def positive_impossible(A):
    G=A.T
    result=linprog(np.zeros(len(A)),A_ub=np.vstack((-G,-G.sum(axis=0))),
                   b_ub=[0]*len(G)+[-1],bounds=(None,None),method='highs')
    if not result.success:return False
    rats=[Fraction(float(x)).limit_denominator(10**5) for x in result.x]
    den=lcm(*(q.denominator for q in rats))
    v=[int(q*den) for q in rats]
    z=[sum(int(x)*y for x,y in zip(row,v)) for row in G]
    return min(z)>=0 and max(z)>0

print("reproduced patterns",len(records),"orbits under reversing ranks and swapping axes",len(orbits),flush=True)
stats=Counter();examples=[]
for obj,wt in sorted(orbits.items()):
    K,p,e,f,B=obj
    any1=any2=False
    for mode in range(3):
        for D in assignments(K,p,e,f,B,mode):
            any1=True;stats['projection assignments (representatives)']+=1
            if positive_impossible(gap_rows(K,B,D,mode)):
                stats['exact linear certificates']+=1;continue
            any2=True;stats['gap survivors (representatives)']+=1
            if len(examples)<10:examples.append((obj,mode,D))
    if any1:stats['patterns with assignment (weighted)']+=wt
    if any2:stats['patterns with gap survivor (weighted)']+=wt
print(dict(stats))
for q in examples:print('surviving rank data (K,p,e,f,finite blues), slope regime, intercepts',q)
```
