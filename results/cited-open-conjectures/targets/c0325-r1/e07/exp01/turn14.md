```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
import tempfile, subprocess
import numpy as np
from scipy.optimize import linprog

# Regenerate all 1043 projection assignments *before* the pencil test.
# Work with finite blue triples (x-rank, y-rank, diagonal-intercept-rank).
gen=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
struct P{int x,y,d;};
int K,p,M,X[11],Y[11],mode,ss,os,ord[9],sel[9],freeY[11];
int opt[1331][1331];vector<int> dom[11];
int sg(int v){return (v>0)-(v<0);}
int df(int a,int b,int i){return (a>i)-(b>i);}
P pt(int a){return {a/K/K,a/K%K,a%K};}
bool may(int x,int y,int u,int v,int d){
 if(x==d||y==d||u==d||v==d)return false;
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++)for(int j=i;j<K-1;j++){
  int z=df(x,d,i)*df(v,d,j)-df(y,d,i)*df(u,d,j);
  if(i!=j)z+=df(x,d,j)*df(v,d,i)-df(y,d,j)*df(u,d,i);
  pos|=z>0;neg|=z<0;if(pos&&neg)return true;
 }
 return !pos&&!neg;
}
void init(){
 for(int a=0;a<K*K;a++)for(int b=0;b<K*K;b++){
  int x=a/K,y=a%K,u=b/K,v=b%K,bs=0;
  if(x!=y&&u!=v&&x!=u&&y!=v)for(int w=0;w<K;w++)if(may(x,y,u,v,w))bs|=1<<w;
  for(int d=0;d<K;d++)for(int e=0;e<K;e++){
   int m=0;if(d==e)m=bs&(1<<d);
   else for(int t=bs;t;t&=t-1){int w=__builtin_ctz(t);
    if(sg(u-x)*sg(w-x)*sg(d-w)==sg(d-e)&&sg(u-x)*sg(w-u)*sg(e-w)==sg(d-e))m|=1<<w;
   }
   opt[a*K+d][b*K+e]=m;
  }
 }
}
bool compatible(int a,int b){
 P A=pt(a),B=pt(b);
 if(A.x==B.x)return A.y!=B.y&&sg(A.d-B.d)==sg(A.y-B.y)*os;
 if(A.y==B.y)return sg(A.d-B.d)==-ss*sg(A.x-B.x)*os;
 return opt[a][b]&M;
}
void dfs(int i,int weight){
 if(i==9){printf("%d %d %d %d %d",K,M,p,mode,weight);for(int a:sel)printf(" %d",a);puts("");return;}
 int x=ord[i],last=i&&ord[i-1]==x?pt(sel[i-1]).y:-1;
 for(int a:dom[x]){int y=pt(a).y;if(y<=last||!freeY[y])continue;
  bool ok=true;for(int j=0;j<i;j++)if(!compatible(a,sel[j])){ok=false;break;}
  if(ok){sel[i]=a;freeY[y]--;dfs(i+1,weight);freeY[y]++;}
 }
}
void run(int weight){
 for(mode=0;mode<3;mode++){
  ss=mode==0?-1:1;os=mode==2?-1:1;bool ok=true;vector<int> xs;
  for(int x=0;x<K;x++){dom[x].clear();freeY[x]=Y[x];if(!X[x])continue;xs.push_back(x);int ys=0;
   for(int y=0;y<K;y++)if(Y[y]&&x!=y&&(M&((1<<x)|(1<<y))))
    for(int t=M;t;t&=t-1){int d=__builtin_ctz(t);
     if(sg(d-y)*sg(d-x)==ss&&sg(y-x)*sg(d-x)==os){dom[x].push_back((x*K+y)*K+d);ys|=1<<y;}
    }
   if(__builtin_popcount(ys)<X[x])ok=false;
  }
  if(!ok)continue;
  sort(xs.begin(),xs.end(),[](int a,int b){return make_pair(int(dom[a].size())/X[a],-X[a])<make_pair(int(dom[b].size())/X[b],-X[b]);});
  int t=0;for(int x:xs)for(int j=0;j<X[x];j++)ord[t++]=x;assert(t==9);dfs(0,weight);
 }
}
using Key=array<int,35>;
Key key(int rev,int tr){Key a{};a[0]=rev?K-1-p:p;
 for(int i=0;i<K;i++){int j=rev?K-1-i:i;a[1+i]=M>>j&1;a[12+i]=tr?Y[j]:X[j];a[23+i]=tr?X[j]:Y[j];}
 return a;
}
int main(){
 for(K=8;K<=11;K++){init();int full=(1<<K)-1;
  for(M=0;M<=full;M++)if(__builtin_popcount(M)==7){
   vector<pair<int,int>> ext;
   for(int i=0;i<K;i++)if(!(M>>i&1))for(int j=0;j<K;j++)if(!(M>>j&1))ext.push_back({i,j});
   for(auto [i,j]:ext)for(auto [u,v]:ext){
    if((M|(1<<i)|(1<<j)|(1<<u)|(1<<v))!=full)continue;
    for(p=0;p<K;p++)if(M>>p&1){
     for(int k=0;k<K;k++)X[k]=Y[k]=k!=p&&(M>>k&1);
     X[i]+=2;X[j]++;Y[u]+=2;Y[v]++;
     vector<Key> orb;for(int r:{0,1})for(int t:{0,1})orb.push_back(key(r,t));
     sort(orb.begin(),orb.end());if(orb[0]==key(0,0))run(unique(orb.begin(),orb.end())-orb.begin());
    }
   }
  }
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    src=Path(d)/'q.cpp'; exe=Path(d)/'q'
    src.write_text(gen)
    subprocess.run(['g++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
    records=subprocess.check_output([str(exe)],text=True).splitlines()
assert len(records)==1043

@lru_cache(None)
def gap(K,x,y):
    return tuple(int(i<x)-int(i<y) for i in range(K-1))
@lru_cache(None)
def prod(a,b):
    return tuple(a[i]*b[j]+(a[j]*b[i] if j!=i else 0)
                 for i in range(len(a)) for j in range(i,len(a)))
def row(a,b,c,d):
    v=tuple(i-j for i,j in zip(prod(a,b),prod(c,d)))
    g=gcd(*v)
    if not g:return ()
    g*=1 if next(i for i in v if i)>0 else -1
    return tuple(i//g for i in v)
def sg(a):return (a>0)-(a<0)
def options(K,M,A,B):
    x,y,a=A;u,v,b=B
    if x==u or y==v:return {-1:()}
    out={}
    for w in M:
        if w in (x,y,u,v):continue
        if a==b:
            if w!=a:continue
        elif not sg(u-x)*sg(w-x)*sg(a-w)==sg(u-x)*sg(w-u)*sg(b-w)==sg(a-b):continue
        r=row(gap(K,x,w),gap(K,v,w),gap(K,y,w),gap(K,u,w))
        if not r or min(r)<0<max(r):out[w]=r
    assert out
    return out

stats=Counter()
@lru_cache(maxsize=24000)
def cert(rows):
    if not rows:return False
    A=np.array(sorted(rows),dtype=np.int64)
    G=A.T
    z=linprog(np.zeros(len(A)),A_ub=np.vstack((-G,-G.sum(axis=0))),b_ub=[0]*len(G)+[-1],
              bounds=(None,None),method='highs')
    if not z.success:return False
    for lim in (50,1000,100000,10000000):
        rats=[Fraction(float(x)).limit_denominator(lim) for x in z.x]
        den=lcm(*(q.denominator for q in rats));v=[int(q*den) for q in rats]
        y=[sum(int(c)*u for c,u in zip(col,v)) for col in G]
        if min(y)>=0 and max(y)>0:
            stats['distinct verified positive-orthant contradictions']+=1
            stats['max certificate support']=max(stats['max certificate support'],sum(t!=0 for t in v))
            return True
    return False

surv=[]
for record in records:
    K,mb,p,mode,wt,*vs=map(int,record.split())
    M=tuple(w for w in range(K) if mb>>w&1)
    B=[(h//K//K,h//K%K,h%K) for h in vs]
    common=set()
    for (x,y,a),(u,v,b) in combinations(B,2):
        r=row(gap(K,x,a),gap(K,v,b),gap(K,y,a),gap(K,u,b))
        if r:common.add(r)
    R=frozenset(common)
    if cert(R):
        stats['common slope']+=1;continue
    opt=[options(K,M,A,C) for A,C in combinations(B,2)]
    fixed=[next(iter(q.items())) for q in opt if len(q)==1]
    R=R.union(r for _,r in fixed if r)
    if cert(R):
        stats['common slope + forced finite lines']+=1;continue
    required=set(M)-{p}
    seen={d for x,y,d in B}|{w for w,_ in fixed}
    ambiguous=sorted([q for q in opt if len(q)>1],key=len)
    # Search all surviving choices without using local-pencil exclusions.
    # A true result here is merely a positive-moment relaxation survivor.
    def dfs(k,R,W,path):
        if not required<=W.union(*(q.keys() for q in ambiguous[k:])):
            stats['nodes missing unsafe witness']+=1;return 0
        if k==len(ambiguous):
            if len(surv)<12:surv.append((K,M,p,mode,sorted(B),path))
            return 1
        n=0
        for w,r in ambiguous[k].items():
            S=R|{r} if r else R
            if S!=R and cert(S):
                stats['branch positive-orthant prunes']+=1
            else:n+=dfs(k+1,S,W|{w},path+(w,))
        return n
    leaves=dfs(0,R,seen,())
    stats['surviving branches']+=leaves
    stats['assignments with a surviving branch' if leaves else 'rejected by owner alternatives/unsafety']+=1
print("8,10 six red on p-line, AB meets it at unmarked point:",len(records),"projection assignments;",dict(stats))
for t in surv:print("unresolved rank data (K,marks,p,regime,blue (x,y,d),chosen owners)",t)
```
