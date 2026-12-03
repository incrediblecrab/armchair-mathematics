```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from pathlib import Path
from math import lcm
from fractions import Fraction
import subprocess, tempfile
import numpy as np
from scipy.optimize import linprog

# Rebuild the seven-on-L case with a red point at infinity. Enumerate
# rank orders only; the gaps between consecutive levels remain arbitrary.
src = r'''
#include <algorithm>
#include <cstdio>
#include <vector>
using namespace std;
using V=vector<int>;
struct P{int x,y;};
int K,p,e,f,can[81][81],side[81][81][8],cache[81][81][81]; V M;
int sg(int t){return (t>0)-(t<0);}
int df(int a,int b,int i){return (a>i)-(b>i);}
P pt(int a){return {a/K,a%K};}
int det(P a,P b,P c){
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++)for(int j=i;j<K-1;j++){
  int z=df(a.x,c.x,i)*df(b.y,c.y,j)-df(a.y,c.y,i)*df(b.x,c.x,j);
  if(i!=j)z+=df(a.x,c.x,j)*df(b.y,c.y,i)-df(a.y,c.y,j)*df(b.x,c.x,i);
  pos|=z>0;neg|=z<0;
 }
 return pos==neg?0:pos?1:-1;
}
bool pencil(const V&G,int a){
 P A=pt(a); V W,D;
 for(int b:G)if(pt(b).x!=A.x&&pt(b).y!=A.y){W.push_back(b);D.push_back(can[a][b]);}
 int n=W.size(),ok[8][8][8]{};
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  int &v=cache[a][W[i]][W[j]];
  if(v==2)v=det(pt(W[i]),pt(W[j]),A);
  for(int h=0;h<8;h++)if(D[i]>>h&1)for(int k=0;k<8;k++)if(D[j]>>k&1){
   int t=sg(k-h)*sg(A.y-A.x)*side[a][W[i]][h]*side[a][W[j]][k];
   if(!v||v==t){ok[i][j][h]|=1<<k;ok[j][i][k]|=1<<h;}
  }
 }
 auto dfs=[&](auto&&self,int used)->bool{
  if(used==(1<<n)-1)return true;int i=-1;
  for(int j=0;j<n;j++)if(!(used>>j&1)&&(i<0||__builtin_popcount(D[j])<__builtin_popcount(D[i])))i=j;
  for(int v=D[i];v;v&=v-1){
   int h=__builtin_ctz(v);V T=D;bool good=true;
   for(int j=0;j<n;j++)if(j!=i&&!(used>>j&1))if(!(D[j]&=ok[i][j][h]))good=false;
   if(good&&self(self,used|(1<<i)))return true;D.swap(T);
  }
  return false;
 };
 return dfs(dfs,0);
}
int main(){
 for(K=8;K<=9;K++)for(e=0;e<K;e++)for(f=0;f<K;f++)if((K==8)==(e==f)){
  M.clear();for(int i=0;i<K;i++)if(i!=e&&i!=f)M.push_back(i);
  for(int a=0;a<K*K;a++)for(int b=0;b<K*K;b++){
   fill(cache[a][b],cache[a][b]+K*K,2);can[a][b]=0;
   P A=pt(a),B=pt(b);if(A.x==B.x||A.y==B.y)continue;
   for(int h=0;h<7;h++){int d=M[h];
    if(d==A.x||d==A.y||d==B.x||d==B.y)continue;
    if(!det(A,B,{d,d})){can[a][b]|=1<<h;side[a][b][h]=sg(B.x-A.x)*sg(d-A.x);}
   }
   bool pos=false,neg=false;
   for(int j=0;j<K-1;j++){int t=df(B.y,A.y,j)-df(B.x,A.x,j);pos|=t>0;neg|=t<0;}
   if(pos==neg){can[a][b]|=128;side[a][b][7]=sg(B.x-A.x);}
  }
  for(int v=0;v<7;v++){
   p=M[v];V X=M;X.erase(X.begin()+v);V Y=X;
   X.insert(X.end(),2,e);Y.insert(Y.end(),2,f);sort(X.begin(),X.end());sort(Y.begin(),Y.end());
   do{
    V G;bool good=true;
    for(int i=0;i<8;i++){
     if(X[i]==Y[i]||(X[i]==e&&Y[i]==f)||(i&&Y[i]==Y[i-1]&&X[i]<=X[i-1])){good=false;break;}
     int a=X[i]*K+Y[i];
     for(int b:G)if(pt(b).x!=X[i]&&pt(b).y!=Y[i]&&!can[a][b]){good=false;break;}
     if(!good)break;G.push_back(a);
    }
    if(!good)continue;
    for(int a:G)if(!pencil(G,a)){good=false;break;}
    if(good){printf("%d %d %d %d",K,p,e,f);for(int a:G)printf(" %d",a);puts("");}
   }while(next_permutation(X.begin(),X.end()));
  }
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    a=Path(d)/'q.cpp'; b=Path(d)/'q'
    a.write_text(src)
    subprocess.run(['g++','-O3','-std=c++17',str(a),'-o',str(b)],check=True)
    records=subprocess.check_output([str(b)],text=True).splitlines()
assert len(records)==222
def canon(K,p,e,f,B):
    out=[]
    for rev in (False,True):
        cv=lambda t: K-1-t if rev else t
        for tr in (False,True):
            T=tuple(sorted((cv(y),cv(x)) if tr else (cv(x),cv(y)) for x,y in B))
            out.append((K,cv(p),cv(f if tr else e),cv(e if tr else f),T))
    return min(out)
orbits=Counter()
for r in records:
    K,p,e,f,*v=map(int,r.split())
    orbits[canon(K,p,e,f,tuple(divmod(t,K) for t in v))]+=1
assert len(orbits)==60

# Degree-two monomial column h_ij represents the product of two
# positive gaps. Dropping h_ij=g_i*g_j is a relaxation, so an exact
# obstruction in the positive orthant suffices.
def sg(x):return int(x>0)-int(x<0)
@lru_cache(None)
def diff(K,a,b):
    return np.array([int(a>i)-int(b>i) for i in range(K-1)],dtype=np.int64)
@lru_cache(None)
def indices(K):return np.triu_indices(K-1)
def prod(K,u,v):
    A=np.outer(u,v)
    return (A+np.tril(A,-1).T)[indices(K)]
def norm(v):
    g=int(np.gcd.reduce(v))
    if not g:return tuple(map(int,v))
    w=v//g
    if w[np.flatnonzero(w)[0]]<0:w=-w
    return tuple(map(int,w))
@lru_cache(None)
def lines(K,M,A,B):
    x,y=A;u,v=B
    if x==u or y==v:return {}
    opts={}
    for d in M:
        if d in (x,y,u,v):continue
        row=prod(K,diff(K,x,d),diff(K,v,d))-prod(K,diff(K,y,d),diff(K,u,d))
        if not row.any() or min(row)<0<max(row):opts[d]=(norm(row),)
    w=diff(K,x,u)-diff(K,y,v)
    if not w.any() or min(w)<0<max(w):
        opts[K]=tuple(norm(prod(K,w,row)) for row in np.eye(K-1,dtype=np.int64))
    return opts

def assignments(K,p,e,f,B):
    M=tuple(i for i in range(K) if i not in (e,f))
    for mode,(ss,os) in enumerate(((-1,1),(1,1),(1,-1))):
        dom=[tuple(d for d in M if d not in (x,y) and
                   sg(d-y)*sg(d-x)==ss and sg(y-x)*sg(d-x)==os) for x,y in B]
        if not all(dom):continue
        def options(i,j,a,b):
            x,y=B[i];u,v=B[j]
            if x==u:return {-1:()} if sg(a-b)==sg(y-v)*os else {}
            if y==v:return {-2:()} if sg(a-b)==-ss*sg(x-u)*os else {}
            opts=lines(K,M,B[i],B[j])
            if a==b:return {a:opts[a]} if a in opts else {}
            def allowed(w):
                l=sg(u-x)*(1 if w==K else sg(w-x))
                r=sg(u-x)*(1 if w==K else sg(w-u))
                return l*sg(a-w)==r*sg(b-w)==sg(a-b)
            return {w:q for w,q in opts.items() if allowed(w)}
        ok={(i,j,a,b):opts for i,j in combinations(range(8),2)
            for a in dom[i] for b in dom[j] if (opts:=options(i,j,a,b))}
        def rec(rem,D):
            if not rem:
                T=tuple(s[0] for s in D)
                yield mode,T,[ok[i,j,T[i],T[j]] for i,j in combinations(range(8),2)]
                return
            i=min(rem,key=lambda j:len(D[j]));tail=rem-{i}
            for a in D[i]:
                F=D[:];F[i]=(a,)
                for j in tail:
                    F[j]=tuple(b for b in D[j] if
                               ((i,j,a,b) if i<j else (j,i,b,a)) in ok)
                if all(F):yield from rec(tail,F)
        yield from rec(set(range(8)),dom)

certs=Counter()
def contradiction(rows):
    if not rows:return False
    A=np.array(sorted(rows),dtype=np.int64)
    G=A.T
    z=linprog(np.zeros(len(A)),A_ub=np.vstack((-G,-G.sum(axis=0))),
              b_ub=[0]*len(G)+[-1],bounds=(None,None),method='highs')
    if not z.success:return False
    for limit in (100,10000,10000000):
        rats=[Fraction(float(x)).limit_denominator(limit) for x in z.x]
        den=lcm(*(q.denominator for q in rats));v=[int(q*den) for q in rats]
        y=[sum(int(c)*u for c,u in zip(row,v)) for row in G]
        if min(y)>=0 and max(y)>0:
            certs['verified integer separating vectors']+=1
            certs['max nonzero multiplier count']=max(certs['max nonzero multiplier count'],
                                                      sum(u!=0 for u in v))
            return True
    return False

stats=Counter();left=[]
for obj,wt in sorted(orbits.items()):
    K,p,e,f,B=obj
    for mode,D,opts in assignments(*obj):
        stats['projection assignments']+=1
        # The eight rays from (d_i,d_i) to B_i have the same slope.
        rows=set()
        for i,j in combinations(range(8),2):
            x,y=B[i];u,v=B[j];a,b=D[i],D[j]
            rows.add(norm(prod(K,diff(K,x,a),diff(K,v,b))-prod(K,diff(K,y,a),diff(K,u,b))))
        rows={r for r in rows if any(r)}
        if contradiction(rows):
            stats['rejected by common slope alone']+=1;continue
        # A finite pair with only one allowed diagonal intercept imposes
        # exact equalities, including *all* multiples by a gap if linear.
        forced=rows.union(*(next(iter(q.values())) for q in opts if len(q)==1))
        forced={r for r in forced if any(r)}
        if contradiction(forced):
            stats['rejected by common slope + forced finite pairs']+=1;continue
        req=set(range(K))-{p,e,f}
        req.add(K)  # diagonal red direction needs a slope-1 pair
        witnessed=set(D)|{next(iter(q)) for q in opts if len(q)==1}
        branches=sorted((q for q in opts if len(q)>1),key=len)
        leaves=[]
        def search(k,R,W,path):
            if not req<=W.union(*(q.keys() for q in branches[k:])):
                stats['witness-union prunes']+=1;return
            if k==len(branches):
                leaves.append(path);return
            for w,new in branches[k].items():
                E=R.union(r for r in new if any(r))
                if E!=R and contradiction(E):
                    stats['moment branch prunes']+=1;continue
                search(k+1,E,W|{w},path+(w,))
        search(0,forced,witnessed,())
        if leaves:
            stats['assignments with surviving leaves']+=1
            stats['leaves']+=len(leaves)
            left.append((obj,mode,D,leaves[:2],len(leaves)))
        else:stats['rejected by disjunction / unsafety']+=1
assert stats['projection assignments']==34
print("case 1: 222 patterns, 60 orbits; exact common-gap test",dict(stats),dict(certs))
for t in left:print("unresolved rank data, regime, intercepts, first paths, #paths:",t)
```
