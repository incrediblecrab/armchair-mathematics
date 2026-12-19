```python
import ctypes
import math
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path
import numpy as np
from sympy import isprime

start = time.monotonic()
src = r'''
#include <algorithm>
#include <cmath>
#include <vector>
using V=std::vector<double>;
struct E {
    int p,N,J,Z; double ip;
    V w,v,inv,fi,fac,sc,A,B,C,U,H;
    static int zlen(int n){int z=1;while(z<n)z*=2;return z;}
    double red(double x) const {return std::fma(-std::nearbyint(x*ip),double(p),x);}
    double mul(double a,double b) const {return red(a*b);}
    int power(int x,int a){long long r=1,b=x;for(;a;a>>=1,b=b*b%p)if(a&1)r=r*b%p;return r;}
    E(int q,int root,int n,int j):p(q),N(n),J(j),Z(zlen(2*n)),ip(1./q),
      w(Z),v(Z),inv(n+2),fi(n+2),fac(n+2),sc(Z+1),A(Z),B(Z),C(Z),U(Z),H(Z){
        for(int h=1;h<Z;h*=2){
            double r=red(power(root,(p-1)/(2*h))),s=red(power((int)r+p,p-2));
            w[h]=v[h]=1;
            for(int i=1;i<h;i++){w[h+i]=mul(w[h+i-1],r);v[h+i]=mul(v[h+i-1],s);}
        }
        for(int z=1;z<=Z;z*=2)sc[z]=red(power(z,p-2));
        inv[1]=fi[0]=fac[0]=1;
        for(int i=1;i<=n+1;i++){
            if(i>1)inv[i]=mul(-(p/i),inv[p%i]);
            fi[i]=mul(fi[i-1],inv[i]);fac[i]=mul(fac[i-1],double(i)*i);
        }
    }
    void fft(V& x,int z,bool back){
        if(!back){
            for(int h=z/2;h;h/=2)for(int b=0;b<z;b+=2*h){
                double *l=x.data()+b,*r=l+h; const double *t=w.data()+h;
                #pragma GCC ivdep
                for(int i=0;i<h;i++){double a=l[i],c=r[i];l[i]=red(a+c);r[i]=mul(a-c,t[i]);}
            }
        }else{
            for(int h=1;h<z;h*=2)for(int b=0;b<z;b+=2*h){
                double *l=x.data()+b,*r=l+h; const double *t=v.data()+h;
                #pragma GCC ivdep
                for(int i=0;i<h;i++){double a=l[i],c=mul(r[i],t[i]);l[i]=red(a+c);r[i]=red(a-c);}
            }
            double s=sc[z];for(int i=0;i<z;i++)x[i]=mul(x[i],s);
        }
    }
    void invert(const V &f,V &g,int L){
        g[0]=1;
        for(int h=1;h<L;h*=2){
            int z=2*h,t=std::min(L,z);
            std::copy_n(f.data(),t,A.data());std::fill(A.begin()+t,A.begin()+z,0);
            std::copy_n(g.data(),h,U.data());std::fill(U.begin()+h,U.begin()+z,0);
            fft(A,z,false);fft(U,z,false);
            for(int i=0;i<z;i++)A[i]=mul(A[i],U[i]);
            fft(A,z,true);std::fill(A.begin(),A.begin()+h,0);
            fft(A,z,false);for(int i=0;i<z;i++)A[i]=mul(-A[i],U[i]);
            fft(A,z,true);std::copy(A.begin()+h,A.begin()+t,g.begin()+h);
        }
    }
    int run(int a,const int* ns,const int* js,int count,int* out){
        V f(N+2),g(N+2),next(N+2);g[0]=1;
        for(int y=0;y<=N-a-1;y++){double b=mul(fi[y],mul(a+1,inv[y+a+1]));f[y]=mul(b,b);}
        for(int j=a+1;j<=J;j++){
            int L=N-j+1;
            if(f[0]!=1)return -j;
            for(int i=0;i<count;i++)if(js[i]==j){
                int n=ns[i];double t=mul(f[n-j],mul(fac[n],mul(fi[j],fi[j])));
                out[i]=(t<0?t+p:t);
            }
            if(j==J)break;
            int z=zlen(2*L-1);
            for(int i=0;i<L;i++){A[i]=f[i];B[i]=mul(f[i],i);C[i]=mul(B[i],i);}
            for(V* x:{&A,&B,&C}){std::fill(x->begin()+L,x->begin()+z,0);fft(*x,z,false);}
            for(int i=0;i<z;i++)A[i]=red(mul(A[i],C[i])-mul(B[i],B[i]));
            fft(A,z,true);std::copy(A.begin()+1,A.begin()+L,H.begin());
            if(j!=a+1){
                std::fill(H.begin()+L-1,H.begin()+z,0);fft(H,z,false);
                std::copy_n(g.data(),L-1,B.data());std::fill(B.begin()+L-1,B.begin()+z,0);
                fft(B,z,false);for(int i=0;i<z;i++)H[i]=mul(H[i],B[i]);
                fft(H,z,true);
            }
            double t=mul(j+1,inv[j]);t=mul(t,t);
            for(int i=0;i<L-1;i++)next[i]=mul(t,H[i]);
            if(j+1<J)invert(f,g,L-2);
            f.swap(next);
        }
        return 0;
    }
};
extern "C" int get(int p,int root,int a,int N,int J,const int* ns,const int* js,int m,int* out){
    E e(p,root,N,J);return e.run(a,ns,js,m,out);
}
'''
tmp = tempfile.TemporaryDirectory()
base = Path(tmp.name)
(base/"e.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","-fno-trapping-math","-fno-math-errno",
                "-fPIC","-shared",str(base/"e.cpp"),"-o",str(base/"e.so")],check=True)
lib = ctypes.CDLL(str(base/"e.so"))
arr = np.ctypeslib.ndpointer(dtype=np.int32,ndim=1,flags="C_CONTIGUOUS")
lib.get.argtypes = [ctypes.c_int]*5+[arr,arr,ctypes.c_int,arr]

widths = {1024: range(51,65), 2048: range(76,92)}
centers = {1024: range(59,64), 2048: range(77,91)}
keys = [(n,j) for n,js in widths.items() for j in js]
ns,js = (np.array(x,np.int32) for x in zip(*keys))
out = np.zeros_like(ns)
N,J = int(max(ns)),int(max(js))
Z = 1 << (2*N-1).bit_length()
bound = math.factorial(N)
mods = []
M = 1
for b in range(((1<<26)-2)//Z,0,-1):
    p = b*Z+1
    if not isprime(p): continue
    root = 2
    while pow(root,(p-1)//2,p) != p-1: root += 1
    mods.append((p,root,M,pow(M,-1,p)))
    M *= p
    if M>bound: break
assert M>bound
print("CRT",len(mods),"primes;",M.bit_length(),">=",bound.bit_length(),"bits",flush=True)

# The lower median d is the first d with 2*Q[d+1] <= Q[0].
# A switch at fixed d means gap > d has a strict majority at some
# width in the triple and not at another width in the same triple.
Q, med, records = [], {}, []
S = 10**24
def fl(x): return (S*x.numerator)//x.denominator

for a in range(min(js)):
    t = time.monotonic()
    x = [0]*len(keys)
    for p,root,m,iv in mods:
        if time.monotonic()-start > 284:
            print("time limit; last fully reconstructed pinned count:",a-1,flush=True)
            sys_exit = True
            break
        status = lib.get(p,root,a,N,J,ns,js,len(keys),out)
        if status: raise ArithmeticError((p,a,status))
        x = [v+m*((int(y)-v)*iv%p) for v,y in zip(x,out)]
    else:
        sys_exit = False
    if sys_exit: break
    q = dict(zip(keys,x)); Q.append(q)
    print("a",a,"seconds",round(time.monotonic()-t,2),flush=True)
    if a==0:
        assert all(0<q[n,j]<=math.factorial(n) for n,j in keys)
        for n,ks in centers.items():
            ds = []
            for k in ks:
                l,c,r = (q[n,j] for j in (k-1,k,k+1))
                D = c*c-l*r
                if D<=0: print("NONPOSITIVE ACTUAL GAP",n,k,*map(hex,(l,c,r,D)),flush=True)
                ds.append((Fraction(D,c*c),k))
            v,k = min(ds)
            print("actual",n,"centers",len(ds),"positive",sum(z>0 for z,_ in ds),
                  "minimum k,floor(10^24 D/P_k^2)",k,fl(v),flush=True)
        continue
    assert all(0<=q[key]<=Q[-2][key] for key in keys)
    for key in keys:
        if key not in med and 2*q[key]<=Q[0][key]:
            assert 2*Q[-2][key]>Q[0][key]
            med[key] = a-1
            if 2*q[key]==Q[0][key]: print("exact half-mass equality",key,a-1)
    for n,ks in centers.items():
        for k in ks:
            jj = [(n,j) for j in (k-1,k,k+1)]
            l,c,r = (Q[0][key] for key in jj)
            al,ac,ar = (q[key] for key in jj)
            if len({2*q[key]>Q[0][key] for key in jj})==1: continue
            bl,bc,br = l-al,c-ac,r-ar
            DA,DB = ac*ac-al*ar,bc*bc-bl*br
            X = 2*ac*bc-al*br-bl*ar
            W,D = DA+DB,c*c-l*r
            assert W+X==D
            ratio = Fraction(X,W) if W else None
            records.append((n,k,a-1,ratio))
            print("switch n,k,d",n,k,a-1,"floors 10^24*(DA,DB,X,D)/P_k^2",
                  [S*z//(c*c) for z in (DA,DB,X,D)],"floor 10^24 X/W",
                  fl(ratio) if W else None,flush=True)
    print("medians known",len(med),"/",len(keys),flush=True)
    if len(med)==len(keys): break

for n,js0 in widths.items():
    print("medians at widths",n,js0[0],"through",js0[-1],":",[med.get((n,j)) for j in js0])
    rows = [(v,k,d) for n0,k,d,v in records if n0==n and v is not None]
    if rows:
        print("switches",len(rows),"distinct centers",len({k for _,k,_ in rows}),
              "extrema (floor(10^24 X/W),k,d)",
              [(fl(v),k,d) for v,k,d in (min(rows),max(rows))])
print("complete",len(med)==len(keys),"seconds",round(time.monotonic()-start,2),flush=True)
tmp.cleanup()
```
