```python
from math import comb, isqrt, prod
from fractions import Fraction as F
from itertools import product
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from importlib.util import find_spec
import ctypes as ct
import shutil, subprocess
import numpy as np
from sympy import Matrix, primerange

# Several consecutive prime joins in one affine lattice. Fix the FIRST
# occupied additive digit to 1 or 2 before reducing the basis. No division
# by 2 of an unknown suffix is valid or needed here.
def lattice(n,s,ps):
    t = n-ps[-1]+1
    D = t-s
    B = [[int(i==j) for j in range(D)] for i in range(D)]
    for p in ps:
        r = n-p
        E = [(int((-1)**d * comb(r,min(d,r-d)) * (2*d-n)**(n%2) % p)
              if d<=r else 0) for d in range(s,t)]
        H = [x*(2*d-n)**2%p for x,d in zip(E,range(s,t))]
        a,b = r-s-1,r-s
        assert 1<=a<b<D and B[a][a]==B[b][b]==1
        assert sum(map(abs,B[a]))==sum(map(abs,B[b]))==1
        inv = pow((E[a]*H[b]-E[b]*H[a])%p,-1,p)
        for i,row in enumerate(B):
            if i in (a,b): continue
            u = sum(x*y for x,y in zip(row,E))%p
            v = sum(x*y for x,y in zip(row,H))%p
            x = inv*(E[b]*v-H[b]*u)%p
            y = inv*(H[a]*u-E[a]*v)%p
            row[a] += x if 2*x<=p else x-p
            row[b] += y if 2*y<=p else y-p
        B[a][a] = B[b][b] = p
    return B

def reduce(B):
    if find_spec("flint"):
        from flint import fmpz_mat
        R=fmpz_mat(B).lll()
        return [[int(R[i,j]) for j in range(len(B))] for i in range(len(B))]
    return [list(map(int,r)) for r in Matrix(B).lll(delta=F(3,4)).tolist()]

def geometry(B):
    V = [row[1:] for row in B[1:]]
    R = reduce(V)
    D=len(R)
    for row in R:
        a=row[:]
        for j,r in enumerate(V):
            q,rem=divmod(a[j],r[j])
            assert not rem
            if q:
                for k in range(j,D): a[k]-=q*r[k]
    # Fraction-free GS for the reduced rows and both affine targets.
    A=R+[[1-i*v for v in B[0][1:]] for i in (1,2)]
    G=[[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
    norms=[]
    mu=[[F(0)]*D for _ in A]
    prev=1
    for k in range(D):
        p=G[k][k]
        assert p>0
        norms.append(F(p,prev))
        for i in range(k+1,D+2):
            mu[i][k]=F(G[i][k],p)
        for i in range(k+1,D+2):
            for j in range(i,D+2):
                v,r=divmod(p*G[i][j]-G[i][k]*G[j][k],prev)
                assert not r
                G[i][j]=G[j][i]=v
        prev=p
    assert prev==prod(V[j][j] for j in range(D))**2
    targets=[]
    for i in (D,D+1):
        center=A[i][:]
        y=mu[i][:]
        for j in reversed(range(D)):
            z=round(y[j])
            y[j]-=z
            if z:
                for k in range(j): y[k]-=z*mu[j][k]
                for k in range(D): center[k]-=z*R[j][k]
        assert all(abs(q)<=F(1,2) for q in y)
        targets.append((y,center))
    return R,mu[:D],norms,targets

src=r'''
#include <stdint.h>
#include <stdlib.h>
#include <math.h>
#define M 128
#define Q 65536LL
#define SCALE 4096LL
static int n; static int64_t lim,nodes,ans;
static const int64_t *basis,*mu,*cn,*center;
static int64_t rem[M],z[M];
static int64_t root(int64_t x){
  int64_t k=(int64_t)sqrt((double)x);
  while(k>0 && k>x/k)--k;
  while(k+1<=x/(k+1))++k;
  return k;
}
static int64_t fl(int64_t a){return a>=0?a/Q:-((-a+Q-1)/Q);}
static void walk(int j,int64_t remaining,int64_t error){
  if(ans) return;
  if(++nodes>lim || error>10000000){ans=2;return;}
  if(j<0){
    for(int k=0;k<n;k++){
      int64_t a=-center[k];
      for(int i=0;i<n;i++)a+=z[i]*basis[i*n+k];
      if(a < -1 || a>1)return;
    }
    ans=1;return;
  }
  int64_t y=rem[j],width=root(remaining/cn[j])+error;
  int64_t lo=-fl(-(y-width)),hi=fl(y+width);
  for(int64_t x=lo;x<=hi && !ans;x++){
    int64_t d=llabs(x*Q-y)-error;
    if(d<0)d=0;
    int64_t spent=cn[j]*d*d;
    z[j]=x;
    if(x)for(int k=0;k<j;k++)rem[k]-=x*mu[j*n+k];
    walk(j-1,remaining-spent,error+llabs(x));
    if(x)for(int k=0;k<j;k++)rem[k]+=x*mu[j*n+k];
  }
}
int64_t box(int d,const int64_t *B,const int64_t *U,const int64_t *N,
            const int64_t *T,const int64_t *C,int64_t cap,int64_t *out){
  n=d;basis=B;mu=U;cn=N;center=C;lim=cap;nodes=ans=0;
  for(int j=0;j<n;j++){rem[j]=T[j];z[j]=0;}
  walk(n-1,(int64_t)n*Q*Q*SCALE,1);
  *out=nodes;return ans;
}
'''
def run(box,n,s,ps,cap):
    B=lattice(n,s,ps)
    R,U,N,T=geometry(B)
    d=len(R)
    assert d<128
    Q=65536
    ar=lambda x:np.ascontiguousarray(x,dtype=np.int64)
    assert max(abs(x) for r in R for x in r)<100000000
    assert max(abs(x) for r in U for x in r)<1000
    weights=[int(v*4096) for v in N]
    if min(weights)<1 or max(weights)>=2**60:
        return [(2,0),(2,0)]
    R=ar(R); U=ar([[round(v*Q) for v in r] for r in U]); N=ar(weights)
    res=[]
    for t,c in T:
        assert max(map(abs,c))<2**60
        # The integer lower bound on squared distance rounds each norm
        # down. Each rounded GS coefficient introduces error <=1/Q,
        # bounded in walk by (1+sum(abs(later coefficients)))/Q.
        nodes=ct.c_int64()
        a=box(d,R,U,N,ar([round(v*Q) for v in t]),ar(c),cap,ct.byref(nodes))
        res.append((int(a),nodes.value))  # 0=proved empty, 1=local word, 2=unfinished
    return res

def main():
    cc=next((shutil.which(c) for c in ("cc","clang","gcc") if shutil.which(c)),None)
    print("C compiler",bool(cc),"FLINT",bool(find_spec("flint")),flush=True)
    if not cc: return
    with TemporaryDirectory() as td:
        f=Path(td)/"box.c"; lib=Path(td)/"box.so"
        f.write_text(src)
        subprocess.run([cc,"-O3","-shared","-fPIC",str(f),"-o",str(lib),"-lm"],check=True)
        box=ct.CDLL(str(lib)).box
        arr=np.ctypeslib.ndpointer(dtype=np.int64,flags="C_CONTIGUOUS")
        box.argtypes=[ct.c_int,arr,arr,arr,arr,arr,ct.c_int64,ct.POINTER(ct.c_int64)]
        box.restype=ct.c_int64
        for n,s,p in ((39,3,29),(43,7,29),(47,9,31),(42,6,31)):
            B=lattice(n,s,[p])
            c=[((-1)**k*comb(n,k)*(2*k-n)**(n%2))%p for k in range(s,n-p+1)]
            ok=[]
            for a in (1,2):
                ok.append(any(all(sum(x*v*(2*k-n)**j for x,v,k in zip((a,)+w,c,range(s,n+1)))%p==0
                                  for j in (0,2)) for w in product(range(3),repeat=len(B)-1)))
            got=run(box,n,s,[p],2000000)
            assert [v for v,_ in got]==list(map(int,ok)),(n,s,got,ok)
            print("affine-box control",n,s,got,flush=True)
        n=8225
        mins=[233,234,235,437,438,439,440,815,833,943,944,945,946,947,
              1279,1280,1281,1282,1283,1705,1706,1707,1708,1709,2447,3079]
        start=monotonic()
        left=[]
        for s in mins:
            if monotonic()-start>225: left.append(s);continue
            pp=list(reversed(list(primerange(n//2+1,n-s+1))))
            # A positive local word is not a full profile. Add primes until
            # both affine boxes are certified empty, or the budget is reached.
            opts=[j for j in range(2,min(len(pp),18)) if
                  34<=n-pp[j-1]+1-s<=78 and n-pp[0]-1-s>=1]
            opts.sort(key=lambda j: abs((n-pp[j-1]+1-s)-52))
            done=[False,False]
            for j in opts[:3]:
                got=run(box,n,s,pp[:j],45000000)
                done=[b or a==0 for b,(a,_) in zip(done,got)]
                print("affine prime join",s,"width",n-pp[j-1]+1-s,"primes",j,
                      "digits 1,2 (status,nodes)",got,flush=True)
                if all(done) or monotonic()-start>225: break
            if not all(done): left.append(s)
        print("remaining minima from pre-asymmetry list",left,
              "elapsed",round(monotonic()-start,2),flush=True)
main()
```
