```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import cache
from collections import Counter
from math import factorial, prod, comb
import subprocess, hashlib, time
import numpy as np

start=time.monotonic()
@cache
def parts(n,w):
    if not n: return ((),)
    return tuple((i,)+s for i in range(min(n,w),0,-1) for s in parts(n-i,i))
P=parts(13,13)[::-1]  # least dominant first
m=len(P)
@cache
def char(beads,cycle):
    if not cycle: return 1
    r=cycle[0]
    return sum((-1)**sum(x-r<y<x for y in beads)*
               char(tuple(sorted((set(beads)-{x})|{x-r})),cycle[1:])
               for x in beads if x>=r and x-r not in beads)
X=[[char(tuple(sorted((a+(0,)*13)[i]+12-i for i in range(13))),s) for s in P] for a in P]
z=[prod(j**v*factorial(v) for j,v in Counter(s).items()) for s in P]
F=factorial(13)
assert all(sum(X[i][r]*X[j][r]*(F//z[r]) for r in range(m))==(i==j)*F for i in range(m) for j in range(i+1))
cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <vector>
using namespace std;
using u=uint32_t;using U=uint64_t;
constexpr int M=101,N=512;
int X[M][M],shape[M][13],ell[M];
U Z[M];
template<u p> u mp(u a,u e){u r=1;for(;e;e>>=1,a=U(a)*a%p)if(e&1)r=U(r)*a%p;return r;}
template<u p> u sub(u a,u b){return a>=b?a-b:a+p-b;}
template<u p> void run(const char *file){
 static u out[5][M][M][N],H[M][M],H0[M][M],L0[M][M],G[M][M],L[M][M],V[M][M],C[M][M],xi[M][M],zi[M];
 u root=mp<p>(3,(p-1)/N),ir=mp<p>(root,p-2),invN=mp<p>(N,p-2);
 u rw[N],isc[N];rw[0]=1;isc[0]=invN;u ic=mp<p>(3,p-2);
 for(int i=1;i<N;i++){rw[i]=U(rw[i-1])*ir%p;isc[i]=U(isc[i-1])*ic%p;}
 for(int r=0;r<M;r++){zi[r]=mp<p>(Z[r]%p,p-2);for(int i=0;i<M;i++)xi[i][r]=(X[i][r]+int(p))%p;}
 u t=3;
 for(int h=0;h<N;h++,t=U(t)*root%p){
 u pw[65],br[65];pw[0]=1;br[0]=0;
 for(int i=1;i<65;i++){pw[i]=U(pw[i-1])*t%p;br[i]=(br[i-1]+pw[i-1])%p;}
 for(int step=0;step<3;step++){
 int k=step==0?0:step+1;
 u fac[14];for(int d=1;d<=13;d++)fac[d]=k==0?mp<p>(sub<p>(1,pw[d]),p-2):(1+pw[d]+(k==3?pw[2*d]:0))%p;
 for(int r=0;r<M;r++){
 u v=zi[r];for(int l=0;l<ell[r];l++)v=U(v)*fac[shape[r][l]]%p;
 for(int i=0;i<M;i++)V[i][r]=U(xi[i][r])*v%p;
 }
 for(int i=0;i<M;i++)for(int j=0;j<=i;j++){
 U s=0;for(int a=0;a<M;a+=12){for(int b=a;b<min(a+12,M);b++)s+=U(V[i][b])*xi[j][b];s%=p;}G[i][j]=s;
 }
 for(int j=0;j<M;j++){
 assert(G[j][j]);u inv=mp<p>(G[j][j],p-2);L[j][j]=1;
 for(int i=j+1;i<M;i++)L[i][j]=U(G[i][j])*inv%p;
 for(int i=j+1;i<M;i++)for(int b=j+1;b<=i;b++)G[i][b]=sub<p>(G[i][b],U(L[i][j])*G[b][j]%p);
 }
 for(int i=0;i<M;i++){
 u hk=1;
 if(k)for(int a=0;a<ell[i];a++)for(int b=1;b<=shape[i][a];b++){
 int l=0;for(int c=a+1;c<ell[i];c++)l+=(shape[i][c]>=b);
 hk=U(hk)*br[k*(shape[i][a]-b)+l+1]%p;
 }
 for(int j=0;j<=i;j++){
 u v=(j==i);for(int b=j;b<i;b++)v=sub<p>(v,U(L[i][b])*H[b][j]%p);
 H[i][j]=v;out[step][i][j][h]=U(hk)*v%p;
 if(!k)L0[i][j]=L[i][j];
 }
 if(k)for(int j=0;j<=i;j++){
 U s=0;for(int a=j;a<=i;a+=12){for(int b=a;b<min(a+12,i+1);b++)s+=U(H[i][b])*L0[b][j];s%=p;}
 out[step+2][i][j][h]=s*hk%p;
 }
 }
 }
 }
 for(int a=0;a<5;a++)for(int i=0;i<M;i++)for(int j=0;j<=i;j++){
 auto v=out[a][i][j];
 for(int b=1,c=0;b<N;b++){int s=N>>1;for(;c&s;s>>=1)c^=s;c^=s;if(b<c)swap(v[b],v[c]);}
 for(int len=2;len<=N;len*=2)for(int b=0;b<N;b+=len)for(int c=0;c<len/2;c++){
 u x=v[b+c],y=U(v[b+c+len/2])*rw[c*(N/len)]%p;v[b+c]=(x+y)%p;v[b+c+len/2]=sub<p>(x,y);
 }
 for(int b=0;b<N;b++)v[b]=U(v[b])*isc[b]%p;
 }
 ofstream f(file,ios::binary);f.write((char*)out,sizeof out);
}
int main(){
 ifstream f("input");for(auto &a:X)for(auto &b:a)f>>b;for(auto &b:Z)f>>b;
 for(int i=0;i<M;i++){f>>ell[i];for(int j=0;j<ell[i];j++)f>>shape[i][j];}
 assert(f);run<998244353>("p");run<1004535809>("q");
}
'''
def trim(v):
    while len(v)>1 and not v[-1]: v.pop()
    return v
def mul1(v,j,sign):
    w=v+[0]*j
    for i,x in enumerate(v): w[i+j]+=sign*x
    return w
def times(v,w):
    a=[0]*(len(v)+len(w)-1)
    for i,x in enumerate(v):
        for j,y in enumerate(w): a[i+j]+=x*y
    return a
with TemporaryDirectory(prefix="gram13-",dir=".") as name:
    r=Path(name).resolve()
    (r/"input").write_text("\n".join(" ".join(map(str,row)) for row in [*X,z,*[[len(s),*s] for s in P]]))
    (r/"g.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17","g.cpp","-o","gram"],cwd=r,check=True)
    subprocess.run([str(r/"gram")],cwd=r,check=True)
    print("Gram interpolation seconds",round(time.monotonic()-start,1),flush=True)
    p,q=998244353,1004535809
    arr=[np.memmap(r/f,dtype=np.uint32,mode="r",shape=(5,m,m,512)) for f in ("p","q")]
    mats=[]; heights=[]
    for a in range(5):
        rows=[];height=0
        for i in range(m):
            x=arr[0][a,i,:i+1].astype(np.int64); y=arr[1][a,i,:i+1].astype(np.int64)
            v=x+p*((((y-x)*pow(p,-1,q))%q))
            v[v>p*q//2]-=p*q
            row=[]
            for w in v:
                nz=np.flatnonzero(w); poly=w[:int(nz[-1])+1].tolist() if len(nz) else []
                height=max(height,sum(map(abs,poly)));row.append(poly)
            rows.append(row)
        mats.append(rows);heights.append(height)
    del arr
D=[1]
for d in range(1,14): D=mul1(D,d,-1)
weights=[]
for k in (0,2,3):
    wk=[]
    for s in P:
        v=D[:] if not k else [1]
        for j in s:
            if k:
                f=[0]*((k-1)*j+1);f[::j]=[1]*k
                v=times(v,f)
            else:
                for h in range(j,len(v)): v[h]+=v[h-j]
                assert not any(v[-j:]);v=v[:-j]
        wk.append(v)
    weights.append(wk)
# A zero evaluation implies a zero residual polynomial: all residual coefficients
# have absolute value < T/2 by these l1 bounds (including sums over basis indices).
Gbound=[sum((F//z[r])*max(abs(X[i][r]) for i in range(m))**2*sum(map(abs,w)) for r,w in enumerate(wk)) for wk in weights]
bound=max([m*h*g for h,g in zip(heights,Gbound)]+[heights[i]+m*heights[0]*heights[i+2] for i in (1,2)])
W=bound.bit_length()+2
T=1<<W
def ev(v):
    s=0
    for a in reversed(v): s=(s<<W)+a
    return s
E=[[[ev(v) for v in row] for row in A] for A in mats]
for si,k in enumerate((0,2,3)):
    diag=[(F//z[j])*ev(w) for j,w in enumerate(weights[si])]
    dx=[[X[i][j]*diag[j] for j in range(m)] for i in range(m)]
    G=[[sum(x*y for x,y in zip(dx[i],X[j]) if y) for j in range(m)] for i in range(m)]
    for i,a in enumerate(P):
        hh=1
        if k:
            for h,g in enumerate(a):
                for c in range(1,g+1):
                    ar=k*(g-c)+1+sum(v>=c for v in a[h+1:])
                    hh*=((T**ar)-1)//(T-1)
        assert E[si][i][i]==hh
        for j in range(i):
            assert sum(x*y for x,y in zip(E[si][i],G[j]) if x and y)==0
        if k:
            for j in range(i+1):
                assert E[si][i][j]==sum(E[si+2][i][b]*E[0][b][j] for b in range(j,i+1) if E[si+2][i][b] and E[0][b][j])
    print("verified defining Schur Gram identities and diagonal, k=",k,"seconds",round(time.monotonic()-start,1),flush=True)
for si,k in enumerate((2,3),3):
    digest=hashlib.sha256();pos=zeros=entries=holes=0; biggest=(0,None)
    for i in reversed(range(m)):
        a=P[i]
        for j in reversed(range(m)):
            b=P[j];v=mats[si][i][j] if j<=i else []
            digest.update((",".join(map(str,v))+"\n").encode())
            if not v: continue
            assert min(v)>=0 and v[-1]==1
            first=next(d for d,x in enumerate(v) if x)
            holes+=v[first:].count(0);pos+=sum(x>0 for x in v);zeros+=v.count(0);entries+=1
            assert len(v)-1==k*sum(comb(s,2) for s in a)+sum(l*s for l,s in enumerate(b))
            if max(v)>biggest[0]: biggest=(max(v),(a,b,v.index(max(v))))
    print("k, entries, positive, zeros to degree bound, internal holes, largest, digest:",k,entries,pos,zeros,holes,biggest,digest.hexdigest())
print("coefficient l1 maxima HL Schur, normalized Mac Schur k=2,3, C k=2,3:",heights,"verification radix bits",W)
```
