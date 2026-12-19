```python
from pathlib import Path
from collections import Counter
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import gcd,lcm
import tempfile,subprocess,time,zlib,base64
import numpy as np
from scipy.optimize import linprog

# (1,8,10), six red on L through p. Put the two exterior reds A,B
# at horizontal and vertical infinity. This time AB contains a RED
# point of L. The diagonal has five finite reds, finite p, and a red
# direction. AB contains exactly one blue T of slope s != 0,1,infty.
# The other nine blues have five red x-levels and four extra x entries,
# and likewise for y. Each axis repeats an extra level (A,B unsafe).
# Exactly ONE finite blue has both coordinates red; the other eight
# have precisely one red coordinate each.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct P{int x,y,d;};
using V=vector<int>;
int K,M,p,X[12],Y[12],ord[9],sel[9],fy[12],mode,ss,os;
int opt[1728][1728];V dom[12];
long long layouts,orbits,nodes,assigns,unions,passed;
int sg(int t){return (t>0)-(t<0);}
int df(int a,int b,int i){return (a>i)-(b>i);}
P pt(int a){return {a/K/K,a/K%K,a%K};}
int det(int x,int y,int u,int v,int d,int e){
 bool pos=false,neg=false;
 for(int i=0;i<K-1;i++)for(int j=i;j<K-1;j++){
  int z=df(x,d,i)*df(v,e,j)-df(y,e,i)*df(u,d,j);
  if(i!=j)z+=df(x,d,j)*df(v,e,i)-df(y,e,j)*df(u,d,i);
  pos|=z>0;neg|=z<0;if(pos&&neg)return 0;
 }
 return pos?1:neg?-1:0;
}
void init(){
 for(int a=0;a<K*K;a++)for(int b=0;b<K*K;b++){
  int x=a/K,y=a%K,u=b/K,v=b%K,bs=0;
  if(x!=y&&u!=v&&x!=u&&y!=v){
   for(int w=0;w<K;w++)if(w!=x&&w!=y&&w!=u&&w!=v&&!det(x,y,u,v,w,w))bs|=1<<w;
   bool pos=false,neg=false;
   for(int i=0;i<K-1;i++){int z=df(x,u,i)-df(y,v,i);pos|=z>0;neg|=z<0;}
   if(pos==neg)bs|=1<<K;
  }
  for(int d=0;d<K;d++)for(int e=0;e<K;e++){
   int m=0;if(d==e)m=bs&(1<<d);
   else for(int t=bs;t;t&=t-1){int w=__builtin_ctz(t);
    int l=sg(u-x)*(w==K?1:sg(w-x));
    int r=sg(u-x)*(w==K?1:sg(w-u));
    if(l*sg(d-w)==sg(d-e)&&r*sg(e-w)==sg(d-e))m|=1<<w;
   }
   opt[a*K+d][b*K+e]=m;
  }
 }
}
bool comp(int a,int b){
 P A=pt(a),B=pt(b);
 if(A.x==B.x)return A.y!=B.y&&sg(A.d-B.d)==sg(A.y-B.y)*os;
 if(A.y==B.y)return sg(A.d-B.d)==-ss*sg(A.x-B.x)*os;
 return opt[a][b]&(M|1<<K);
}
bool pencil(int h){
 P A=pt(sel[h]);int ds[9],ids[9],n=0,ab[9][9][13]{};
 for(int j=0;j<9;j++){P B=pt(sel[j]);if(A.x!=B.x&&A.y!=B.y){
  ids[n]=j;ds[n++]=opt[sel[h]][sel[j]]&(M|1<<K);}}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  P B=pt(sel[ids[i]]),C=pt(sel[ids[j]]);
  int v=det(B.x,B.y,C.x,C.y,A.x,A.y);
  for(int b=ds[i];b;b&=b-1)for(int c=ds[j];c;c&=c-1){
   int r=__builtin_ctz(b),s=__builtin_ctz(c);
   int z=sg(s-r)*sg(A.y-A.x)*sg(B.x-A.x)*(r==K?1:sg(r-A.x))
                              *sg(C.x-A.x)*(s==K?1:sg(s-A.x));
   if(!v||v==z){ab[i][j][r]|=1<<s;ab[j][i][s]|=1<<r;}
  }
 }
 auto dfs=[&](auto&&self,int used)->bool{
  if(used==(1<<n)-1)return true;int i=-1;
  for(int j=0;j<n;j++)if(!(used>>j&1)&&(i<0||__builtin_popcount(ds[j])<__builtin_popcount(ds[i])))i=j;
  for(int b=ds[i];b;b&=b-1){int s=__builtin_ctz(b),sv[9];copy(ds,ds+n,sv);bool ok=true;
   for(int j=0;j<n;j++)if(i!=j&&!(used>>j&1)&&!(ds[j]&=ab[i][j][s]))ok=false;
   if(ok&&self(self,used|(1<<i)))return true;
   copy(sv,sv+n,ds);
  }
  return false;
 };return dfs(dfs,0);
}
void dfs(int i,int both){
 nodes++;
 if(i==9){
  assigns++;assert(both==1);int seen=1<<p;
  for(int j=0;j<9;j++){
   seen|=1<<pt(sel[j]).d;
   for(int h=0;h<j;h++)seen|=opt[sel[j]][sel[h]];
  }
  int need=M|(1<<K);if((seen&need)!=need)return;
  unions++;for(int h=0;h<9;h++)if(!pencil(h))return;
  passed++;printf("%d %d %d %d",K,M,p,mode);for(int a:sel)printf(" %d",a);puts("");return;
 }
 int x=ord[i],last=i&&ord[i-1]==x?pt(sel[i-1]).y:-1;
 for(int a:dom[x]){int y=pt(a).y;if(y<=last||!fy[y])continue;
  int b=both+((M>>x)&(M>>y)&1);if(b>1)continue;
  bool ok=true;for(int j=0;j<i;j++)if(!comp(a,sel[j])){ok=false;break;}
  if(ok){sel[i]=a;fy[y]--;dfs(i+1,b);fy[y]++;}
 }
}
void run(){
 for(mode=0;mode<3;mode++){
  ss=mode==0?-1:1;os=mode==2?-1:1;bool ok=true;V xs;
  for(int x=0;x<K;x++){dom[x].clear();fy[x]=Y[x];if(!X[x])continue;xs.push_back(x);int ys=0;
   for(int y=0;y<K;y++)if(Y[y]&&x!=y&&(M&((1<<x)|(1<<y))))
    for(int t=M;t;t&=t-1){int d=__builtin_ctz(t);
     if(sg(d-y)*sg(d-x)==ss&&sg(y-x)*sg(d-x)==os){dom[x].push_back((x*K+y)*K+d);ys|=1<<y;}
    }
   if(__builtin_popcount(ys)<X[x])ok=false;
  }
  if(!ok)continue;
  sort(xs.begin(),xs.end(),[](int a,int b){return make_pair(int(dom[a].size())/X[a],-X[a])<make_pair(int(dom[b].size())/X[b],-X[b]);});
  int t=0;for(int x:xs)for(int j=0;j<X[x];j++)ord[t++]=x;assert(t==9);dfs(0,0);
 }
}
using Key=array<int,37>;
Key key(int rev,int tr){Key a{};a[0]=rev?K-1-p:p;
 for(int i=0;i<K;i++){int j=rev?K-1-i:i;a[1+i]=M>>j&1;a[13+i]=tr?Y[j]:X[j];a[25+i]=tr?X[j]:Y[j];}
 return a;
}
int main(){
 for(K=7;K<=12;K++){init();int full=(1<<K)-1;
  for(M=0;M<=full;M++)if(__builtin_popcount(M)==6){
   vector<array<int,4>> ext;
   for(int a=0;a<K;a++)if(!(M>>a&1))for(int b=a;b<K;b++)if(!(M>>b&1))
    for(int c=b;c<K;c++)if(!(M>>c&1))for(int d=c;d<K;d++)if(!(M>>d&1)&&(a==b||b==c||c==d))
     ext.push_back({a,b,c,d});
   for(auto a:ext)for(auto b:ext){
    int used=M;for(int i:a)used|=1<<i;for(int i:b)used|=1<<i;if(used!=full)continue;
    for(p=0;p<K;p++)if(M>>p&1){
     for(int k=0;k<K;k++)X[k]=Y[k]=k!=p&&(M>>k&1);
     for(int i:a)X[i]++;for(int i:b)Y[i]++;
     layouts++;auto z=key(0,0);
     if(key(0,1)<z||key(1,0)<z||key(1,1)<z)continue;
     orbits++;run();
    }
   }
  }
  fprintf(stderr,"K<=%d: layouts %lld orbit reps %lld nodes %lld assignments %lld witness union %lld pencils %lld\n",
          K,layouts,orbits,nodes,assigns,unions,passed);
 }
}
'''
t0=time.monotonic()
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'q.cpp'; q=Path(d)/'q';p.write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3',str(p),'-o',str(q)],check=True)
    records=subprocess.check_output([str(q)],text=True).splitlines()

@lru_cache(None)
def gap(K,x,y):
    return tuple(int(i<x)-int(i<y) for i in range(K-1))
@lru_cache(None)
def prod(a,b):
    return tuple(a[i]*b[j]+(a[j]*b[i] if j!=i else 0)
                 for i in range(len(a)) for j in range(i,len(a)))
def norm(v):
    g=gcd(*v)
    if not g:return ()
    g*=1 if next(i for i in v if i)>0 else -1
    return tuple(i//g for i in v)
def row(a,b,c,d):return norm(tuple(i-j for i,j in zip(prod(a,b),prod(c,d))))
def sg(a):return (a>0)-(a<0)
def options(K,M,A,B):
    x,y,a=A;u,v,b=B
    if x==u or y==v:return {-1:()}
    out={}
    for w in (*M,K):
        if w in (x,y,u,v):continue
        if a==b:
            if w!=a:continue
        elif not sg(u-x)*(1 if w==K else sg(w-x))*sg(a-w)==sg(u-x)*(1 if w==K else sg(w-u))*sg(b-w)==sg(a-b):continue
        if w<K:
            r=row(gap(K,x,w),gap(K,v,w),gap(K,y,w),gap(K,u,w))
            if not r or min(r)<0<max(r):out[w]=(r,) if r else ()
        else:
            z=tuple(h-j for h,j in zip(gap(K,x,u),gap(K,y,v)))
            if not any(z) or min(z)<0<max(z):
                out[w]=tuple(norm(prod(z,gap(K,k+1,k))) for k in range(K-1) if any(z))
    assert out
    return out

S=Counter()
@lru_cache(maxsize=4096)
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
            S['verified separators']+=1
            return True
    return False

def process(record):
    K,mb,p,mode,*vs=map(int,record.split())
    M=tuple(w for w in range(K) if mb>>w&1)
    B=[(h//K//K,h//K%K,h%K) for h in vs]
    R=frozenset(v for (x,y,a),(u,w,b) in combinations(B,2)
                if (v:=row(gap(K,x,a),gap(K,w,b),gap(K,y,a),gap(K,u,b))))
    if cert(R):return 'common slope'
    opt=[options(K,M,A,C) for A,C in combinations(B,2)]
    fixed=[next(iter(q.items())) for q in opt if len(q)==1]
    R=R.union(v for _,rs in fixed for v in rs)
    if cert(R):return 'forced finite lines'
    need=(set(M)-{p})|{K}
    seen={d for x,y,d in B}|{w for w,_ in fixed}
    ambiguous=sorted([q for q in opt if len(q)>1],key=len)
    def visit(k,R,W):
        if not need<=W.union(*(q.keys() for q in ambiguous[k:])):return False
        if k==len(ambiguous):return True
        return any(not cert(R.union(rows)) and visit(k+1,R.union(rows),W|{w})
                   for w,rows in ambiguous[k].items())
    return 'unresolved' if visit(0,R,seen) else 'owner alternatives/unsafety'

pending=[]
for i,rec in enumerate(records):
    if time.monotonic()-t0>265:
        pending.extend(records[i:]);break
    reason=process(rec);S[reason]+=1
    if reason=='unresolved':pending.append(rec)
print("8,10 six red, AB meets L at a red: pencil survivors",len(records),
      "exact outcomes",dict(S),"pending",len(pending),flush=True)
if pending:
    raw='\n'.join(pending).encode()
    enc=base64.b85encode(zlib.compress(raw,9)).decode()
    if len(enc)<14000:print("portable pending records",enc)
    else:print("pending examples",pending[:4],"last",pending[-1])
```
