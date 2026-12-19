```python
from itertools import combinations, product
from functools import cache
from fractions import Fraction
from math import gcd, lcm
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess
import numpy as np
import sympy as sp
from scipy.optimize import linprog

V=[(i,j) for i in range(9) for j in range(9-i)]
idx={p:i for i,p in enumerate(V)}
dirs=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def add(p,d,k=1):return p[0]+k*d[0],p[1]+k*d[1]
inc=[[-1]*6 for p in V]
eye=np.eye(45,dtype=np.int64); R=[]
for a,b in zip(dirs[:3],dirs[1:4]):
    for t,p in enumerate(V):
        x,y=add(p,a),add(p,b); z=add(x,b)
        if x not in idx or y not in idx or z not in idx:continue
        e=dirs.index((y[0]-x[0],y[1]-x[1]))
        inc[idx[x]][e]=inc[idx[y]][(e+3)%6]=len(R)
        R.append(eye[idx[x]]+eye[idx[y]]-eye[t]-eye[idx[z]])
R=np.array(R)
inter=[i for i,(x,y) in enumerate(V) if x*y and x+y<8]
T=np.ascontiguousarray(R[:,inter])
bal=[]
for i in inter:
    for j in range(3):
        a,b,c,d=(inc[i][h%6] for h in (j,j+1,j+3,j+4))
        assert np.array_equal(R[a]+R[b],R[c]+R[d])
        bal.append([a,b,c,d])
gap=[];G=[]
for p,d in zip([(0,0),(8,0),(0,8)],[(1,0),(-1,1),(0,-1)]):
    for j in range(1,8):
        x=idx[add(p,d,j)]
        h=[r for r in inc[x] if r!=-1]
        g=2*eye[x]-eye[idx[add(p,d,j-1)]]-eye[idx[add(p,d,j+1)]]
        assert len(h)==2 and np.array_equal(R[h].sum(0),g)
        gap.append(h);G.append(g)
G=np.array(G)
def init(x):return str(np.array(x).tolist()).replace("[","{").replace("]","}")
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <numeric>
using namespace std;
using P=array<int,3>;using Row=array<int,21>;using M=unsigned __int128;
int bal[63][4]=BAL,gap[21][2]=GAP;
int t[84][21]=TABLE;
M bit(int i){return M(1)<<i;}
struct S{
 Row mat[21]{};int rank=0;
 void add(Row a){
  for(int i=0;i<21;i++)if(a[i]){
   auto &b=mat[i];
   if(!b[i]){b=a;++rank;return;}
   int g=gcd(a[i],b[i]),x=b[i]/g,y=a[i]/g;
   a[i]=0;g=0;
   for(int j=i+1;j<21;j++){
    long long v=(long long)x*a[j]-(long long)y*b[j];
    if(abs(v)>100000000)abort();
    a[j]=v;g=gcd(g,a[j]);}
   if(!g)return;
   if(g>1)for(int j=i+1;j<21;j++)a[j]/=g;
  }
 }
 bool lift(int x,int y,Row &z){
  int f[2]={x,y},k=0;
  for(int i=0;i<21;i++)if(!mat[i][i])z[i]=f[k++];
  if(k!=2)abort();
  for(int i=20;i>=0;i--)if(mat[i][i]){
   long long s=0;for(int j=i+1;j<21;j++)s-=(long long)mat[i][j]*z[j];
   if(s%mat[i][i])return false;
   if(abs(s/mat[i][i])>1000000)abort();
   z[i]=s/mat[i][i];}
  return true;
 }
};
int main(){
 int rv[128]{},ep[128]{};M seed[3][128]{},L[63],U[63];
 for(int j=0;j<63;j++){auto p=bal[j];L[j]=bit(p[0])|bit(p[1]);U[j]=bit(p[2])|bit(p[3]);}
 for(int w=0;w<128;w++){
  int last=0;
  for(int j=0;j<=7;j++){
   if(j==7 || (w>>j&1)){int k=j+1-last;ep[w]+=k*(k-1)/2;last=j+1;}
   else for(int i=0;i<3;i++){auto p=gap[7*i+j];seed[i][w]|=bit(p[0])|bit(p[1]);}
   if(j<7)rv[w]|=((w>>j)&1)<<(6-j);
  }
 }
 for(int a=0;a<128;a++)for(int b=a;b<128;b++)for(int c=a;c<128;c++){
  int stat=21-ep[a]-ep[b]-ep[c];if(stat!=1 && stat!=2)continue;
  P w={a,b,c},o[6];for(int j=0;j<3;j++){
   o[j]={w[j],w[(j+1)%3],w[(j+2)%3]};
   o[j+3]={rv[w[j]],rv[w[(j+2)%3]],rv[w[(j+1)%3]]};}
  sort(o,o+6);if(o[0]!=w)continue;
  M m=seed[0][a]|seed[1][b]|seed[2][c],old;
  do{old=m;for(int i=0;i<63;i++){
   if((m&L[i])==L[i])m|=U[i];if((m&U[i])==U[i])m|=L[i];}}while(old!=m);
  bool ok=true;for(int i=0;i<21;i++)if((w[i/7]>>(i%7)&1) &&
   (m&bit(gap[i][0])) && (m&bit(gap[i][1])))ok=false;
  if(!ok)continue;
  S s;for(int i=0;i<84;i++)if(m&bit(i)){Row z;copy(t[i],t[i]+21,z.begin());s.add(z);}
  if(s.rank!=19)continue;
  int moves=0;
  for(int x=-4;x<=4 && moves<3;x++)for(int y=-4;y<=4 && moves<3;y++){
   if(!x && !y)continue;Row z{};if(!s.lift(x,y,z))continue;
   bool good=true;for(auto &row:t)if(inner_product(z.begin(),z.end(),row,0)<-1){good=false;break;}
   moves+=good;
  }
  if(moves<3)printf("%d %d %d %d %d\n",a,b,c,stat,moves);
 }
}
'''.replace("TABLE",init(T)).replace("BAL",init(bal)).replace("GAP",init(gap))
with TemporaryDirectory() as td:
    p=Path(td)/"planes.cc";p.write_text(src);exe=str(Path(td)/"planes")
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    records=[tuple(map(int,s.split())) for s in subprocess.check_output([exe],text=True).splitlines()]

def rev(i):return int(f"{i:07b}"[::-1],2)
def orbit(t):
    return {z[i:]+z[:i] for z in (t,tuple(rev(x) for x in t[::-1])) for i in range(3)}
records={r[:3]:r[3:] for r in records}
unexpected={min(orbit(w)) for w in [(42,42,8),(42,10,10),(42,34,10),(42,40,10),
                                   (34,42,10),(40,42,10),(42,34,34)]}
print("exceptional ordered patterns at statistics 1 and 2",
      {s:sum(len(orbit(w)) for w,(u,_) in records.items() if u==s) for s in (1,2)},
      "additional stat-one plane candidates",sum(len(orbit(w)) for w in unexpected),flush=True)

@cache
def lr(p,q,v,cap=None):
    if any(x>y for x,y in zip(p,v)) or any(x>y for x,y in zip(q,v)) or sum(p)+sum(q)!=sum(v):return 0
    k=len(q)
    @cache
    def rows(i,used,above):
        if i==len(v):return 1
        length=v[i]-p[i]; t=min(k,i+1)
        bounds=[min(q[j]-used[j],used[j-1]-used[j]) if j else q[0]-used[0] for j in range(t)]
        tail=[0]*(t+1)
        for j in range(t-1,-1,-1):tail[j]=tail[j+1]+bounds[j]
        a=[0]*k;hits=0
        def fill(j,left,up):
            nonlocal hits
            if j==t:
                if not left:hits+=rows(i+1,tuple(x+y for x,y in zip(used,a)),tuple(a))
                return
            hi=min(bounds[j],left)
            if i:hi=min(hi,up-(v[i]-left))
            for z in range(max(0,left-tail[j+1]),hi+1):
                a[j]=z;fill(j+1,left-z,up+above[j])
                if cap is not None and hits>=cap:break
            a[j]=0
        fill(0,length,p[i-1] if i else 0)
        return hits if cap is None else min(hits,cap)
    return rows(0,(0,)*k,(0,)*k)

H=[]
for r in range(1,8):
    by={}
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        by.setdefault(sum(p),[]).append((I,p))
    @cache
    def coeff(I):return tuple(8*sum(i<k for i in I)-r*k for k in range(1,8))
    for a,L in by.items():
        for b,Q in by.items():
            for I,p in L:
                for J,q in Q:
                    for K,t in by.get(a+b,()):
                        if lr(p,q,t,2)==1:H.append(coeff(I)+coeff(J)+coeff(tuple(7-k for k in K)))
Hg=np.array(H,dtype=np.int64); assert len(Hg)==8499
H=Hg@G
assert not np.any(H%8)
H//=8
def integral(v):
    f=[Fraction(float(x)).limit_denominator(10**7) for x in v]
    d=lcm(*(x.denominator for x in f))
    z=[x.numerator*(d//x.denominator) for x in f]
    return np.array(z,dtype=object),d
def tight(w):
    m={k for i,g in enumerate(gap) if not(w[i//7]>>(i%7)&1) for k in g}
    while True:
        n=len(m)
        for a,b,c,d in bal:
            if a in m and b in m:m.update((c,d))
            if c in m and d in m:m.update((a,b))
        if len(m)==n:return sorted(m)
counts=Counter(); proofs=Counter(); examples={}; actual=0
for w in sorted(records.keys()|unexpected):
    weight=len(orbit(w)); M=tight(w)
    K=sp.Matrix(T[M,:].tolist()).nullspace()
    assert len(K)==2
    U=sp.Matrix.hstack(*K);P=sp.Matrix(T.tolist())*U
    den=int(sp.ilcm(*[z.q for z in U])); U=np.array(U*den,dtype=np.int64)
    P=np.array(P*den,dtype=np.int64)
    varying=np.any(P!=0,axis=1)
    g=np.array([bool(v>>j&1) for v in w for j in range(7)])
    free=[i for i,p in enumerate(V) if p not in [(0,0),(1,0),(0,1)]]
    E=G[~g][:,free]
    A0=np.vstack([R,G[g]])[:,free]; b0=np.r_[varying.astype(int),np.ones(sum(g),dtype=int)]
    Rf=R[:,free]; Hf=H[:,free]; active=set()
    def solve(block):
        while True:
            kk=sorted(active)
            A=np.vstack([A0,*[-Rf[j] for j,cap in block],Hf[kk]])
            b=np.r_[b0,[-cap for j,cap in block],np.ones(len(kk),dtype=int)].astype(int)
            sol=linprog(np.r_[np.zeros(42),1.],A_ub=np.column_stack([-A,-np.ones(len(A))]),b_ub=-b,
                        A_eq=np.column_stack([E,np.zeros(len(E))]),b_eq=np.zeros(len(E)),
                        bounds=[(None,None)]*42+[(0,None)],method='highs-ds')
            assert sol.success
            if sol.fun>1e-7:
                z,_=integral(np.r_[-sol.ineqlin.marginals,sol.eqlin.marginals])
                y,e=z[:len(A)],z[len(A):]
                assert min(y)>=0 and y@b>0 and not np.any(y@A+e@E)
                proofs["exact Farkas"]+=1
                return None
            x,d=integral(sol.x[:-1])
            assert not np.any(E@x) and np.all(A@x>=b*d)
            assert max(map(abs,x),default=0)*500<2**62 and d<2**60
            x=x.astype(np.int64)
            sl=Hf@x
            bad=np.flatnonzero(sl<d)
            if not len(bad):
                proofs["exact rational hive"]+=1
                return x,d
            addrows=bad[np.argsort(sl[bad],kind='stable')[:32]]
            assert not active.intersection(map(int,addrows))
            active.update(map(int,addrows))
    base=solve(())
    if w in unexpected:
        assert base is not None
        actual+=weight
    if w not in records:continue
    s,expected=records[w]
    if base is None:
        counts[s,"no strict plane with interior anchor"]+=weight
        continue
    candidates=[]; guaranteed=[]
    for move in product(range(-4,5),repeat=2):
        if move==(0,0) or np.any((U@move)%den):continue
        delta=(P@move)//den
        opts=tuple((int(j),int(-delta[j]-1)) for j in np.flatnonzero(delta < -1))
        if opts:candidates.append((delta,opts))
        else:guaranteed.append(move)
    assert len(guaranteed)==expected
    def exclude(sol,block):
        x,d=sol;sl=Rf@x
        allowed=[opts for delta,opts in candidates if np.all(sl+d*delta>=0)]
        if not allowed:return False
        for opt in min(allowed,key=len):
            v=solve(block+(opt,))
            if v is not None and not exclude(v,block+(opt,)):return False
        return True
    key="fourth integral hive forced" if exclude(base,()) else "unresolved blocker system"
    counts[s,key]+=weight
    examples.setdefault((s,key),w)
print("strict planes confirmed among 30 stat-one exceptions",actual,flush=True)
print("exceptional-pattern resolution",dict(sorted(counts.items())),"first examples",examples,
      "exact LP certificates",dict(proofs),flush=True)

# Explicit controls on the repeated-block stat-one support: here the real
# fiber is a plane, not a line, so the stretching statistic alone is unsafe.
l=(3,3,2,2,1,1,0,0)
for k in (2,4,6):
    v=(3+k//2,)*4+(3-k//2,)*4
    b=(l,l,v)
    gapv=[x-y for p in (l,l,tuple(-z for z in v[::-1])) for x,y in zip(p,p[1:])]
    sl=Hg@np.array(gapv)
    assert not np.any(sl%8)
    if min(sl)>0:
        F=[lr(*(tuple(M*x for x in p) for p in b)) for M in (1,2,3)]
        print("strict stat-one plane control",b,"minimum Horn slack",min(sl)//8,"F(1..3)",F,flush=True)
```
