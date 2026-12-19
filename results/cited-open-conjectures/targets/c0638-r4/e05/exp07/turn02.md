```python
import os, tempfile, subprocess, ctypes, time, math, sys
from pathlib import Path
import numpy as np
from sympy import isprime, primitive_root

# Reuse this session-private engine in the remaining parameter batches.
work = Path(tempfile.mkdtemp(prefix="lis-cutoff-"))
print("engine directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <vector>
using V=std::vector<double>;
struct Engine{
    int p,N,J,Z; double ip;
    V w,iw,inv,ifac,fac2,scale,A,B,C,U,E;
    double red(double x) const {return std::fma(-std::nearbyint(x*ip),double(p),x);}
    double mul(double x,double y) const {return red(x*y);}
    int power(int x,int a){long long v=1,b=x;for(;a;a>>=1,b=b*b%p)if(a&1)v=v*b%p;return v;}
    static int ceil2(int n){int z=1;while(z<n)z*=2;return z;}
    Engine(int p_,int root,int n,int j):p(p_),N(n),J(j),Z(ceil2(2*(n+1))),ip(1./p),
      w(Z),iw(Z),inv(n+3),ifac(n+2),fac2(n+2),scale(Z+1),A(Z),B(Z),C(Z),U(Z),E(Z){
        for(int h=1;h<Z;h*=2){
            int r=power(root,(p-1)/(2*h)),s=power(r,p-2);
            w[h]=iw[h]=1;
            for(int i=1;i<h;i++){w[h+i]=mul(w[h+i-1],red(r));iw[h+i]=mul(iw[h+i-1],red(s));}
        }
        for(int z=1;z<=Z;z*=2)scale[z]=red(power(z,p-2));
        inv[1]=ifac[0]=fac2[0]=1;
        for(int i=1;i<=n+1;i++){
            if(i>1)inv[i]=mul(-(p/i),inv[p%i]);
            ifac[i]=mul(ifac[i-1],inv[i]);fac2[i]=mul(fac2[i-1],double(i)*i);
        }
    }
    void fft(double* x,int z,bool back){
        if(!back){
            for(int h=z/2;h;h/=2)for(int b=0;b<z;b+=2*h){
                double *l=x+b,*r=l+h; const double *v=w.data()+h;
                #pragma GCC ivdep
                for(int i=0;i<h;i++){double a=l[i],c=r[i];l[i]=red(a+c);r[i]=mul(a-c,v[i]);}
            }
        }else{
            for(int h=1;h<z;h*=2)for(int b=0;b<z;b+=2*h){
                double *l=x+b,*r=l+h; const double *v=iw.data()+h;
                #pragma GCC ivdep
                for(int i=0;i<h;i++){double a=l[i],c=mul(r[i],v[i]);l[i]=red(a+c);r[i]=red(a-c);}
            }
            double s=scale[z];for(int i=0;i<z;i++)x[i]=mul(x[i],s);
        }
    }
    // Newton lifting with cyclic middle products; f[0]=1.
    void invert(const V &f,V &g,int L){
        g[0]=1;
        for(int h=1;h<L;h*=2){
            int z=2*h,t=std::min(L,z);
            std::copy_n(f.data(),t,A.data());std::fill(A.begin()+t,A.begin()+z,0);
            std::copy_n(g.data(),h,U.data());std::fill(U.begin()+h,U.begin()+z,0);
            fft(A.data(),z,false);fft(U.data(),z,false);
            for(int i=0;i<z;i++)A[i]=mul(A[i],U[i]);
            fft(A.data(),z,true);std::fill(A.begin(),A.begin()+h,0);
            fft(A.data(),z,false);for(int i=0;i<z;i++)A[i]=mul(-A[i],U[i]);
            fft(A.data(),z,true);std::copy(A.begin()+h,A.begin()+t,g.begin()+h);
        }
    }
    int run(int a,const int* ns,const int* js,int count,int* out){
        V f(N+2),g(N+2),next(N+2);
        g[0]=1;
        for(int y=0;y<=N-a-1;y++){double b=mul(ifac[y],mul(a+1,inv[y+a+1]));f[y]=mul(b,b);}
        for(int j=a+1;j<=J;j++){
            int L=N-j+1;
            if(f[0]!=1)return -j;
            for(int i=0;i<count;i++)if(js[i]==j){
                int n=ns[i];double v=mul(f[n-j],mul(fac2[n],mul(ifac[j],ifac[j])));
                out[i]=v<0?v+p:v;
            }
            if(j==J)break;
            int z=ceil2(2*L-1);
            for(int i=0;i<L;i++){A[i]=f[i];B[i]=mul(f[i],i);C[i]=mul(B[i],i);}
            for(V* x:{&A,&B,&C}){std::fill(x->begin()+L,x->begin()+z,0);fft(x->data(),z,false);}
            for(int i=0;i<z;i++)A[i]=red(mul(A[i],C[i])-mul(B[i],B[i]));
            fft(A.data(),z,true);
            std::copy(A.begin()+1,A.begin()+L,E.begin());
            if(j!=a+1){
                std::fill(E.begin()+L-1,E.begin()+z,0);fft(E.data(),z,false);
                std::copy_n(g.data(),L-1,B.data());std::fill(B.begin()+L-1,B.begin()+z,0);
                fft(B.data(),z,false);for(int i=0;i<z;i++)E[i]=mul(E[i],B[i]);
                fft(E.data(),z,true);
            }
            double t=mul(j+1,inv[j]);t=mul(t,t);
            for(int i=0;i<L-1;i++)next[i]=mul(t,E[i]);
            if(j+1<J)invert(f,g,L-2);
            f.swap(next);
        }
        return 0;
    }
};
extern "C" int get(int p,int root,int a,int N,int J,const int* ns,const int* js,int m,int* out){
    Engine e(p,root,N,J);return e.run(a,ns,js,m,out);
}
'''
(work/"engine.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-march=native","-fno-trapping-math",
                "-fno-math-errno","-fPIC","-shared",str(work/"engine.cpp"),"-o",str(work/"lis.so")],check=True)
driver = r'''
import ctypes, math, time, pickle
from pathlib import Path
import numpy as np
from sympy import isprime
lib=ctypes.CDLL(str(Path(__file__).with_name("lis.so")))
I=np.ctypeslib.ndpointer(np.int32,1,"C")
lib.get.argtypes=[ctypes.c_int]*5+[I,I,ctypes.c_int,I]
S=10**24
def solve(keys,a,limit=250):
    keys=sorted(set(keys)); ns=np.array([n for n,j in keys],np.int32)
    js=np.array([j for n,j in keys],np.int32); out=np.zeros_like(js)
    N,J=int(max(ns)),int(max(js)); Z=1<<(2*N+1).bit_length()
    # Need maximal 2-power order, not a primitive root for the odd factors.
    bound=math.factorial(N); checkpoint=Path(__file__).with_name(f"crt-{N}-{J}-{a}.pkl")
    if checkpoint.exists():
        saved,M,X,b,num=pickle.loads(checkpoint.read_bytes());assert saved==keys
    else:
        M,X,b,num=1,[0]*len(keys),((1<<26)-2)//Z+1,0
    t=time.monotonic()
    while M<=bound and time.monotonic()-t<limit:
        b-=1;p=b*Z+1
        if not isprime(p): continue
        r=2
        while pow(r,(p-1)//2,p)!=p-1:r+=1
        status=lib.get(p,r,a,N,J,ns,js,len(keys),out)
        if status:raise ArithmeticError((p,status))
        c=pow(M,-1,p)
        X=[x+M*((int(y)-x)*c%p) for x,y in zip(X,out)]
        M*=p;num+=1
    checkpoint.write_bytes(pickle.dumps((keys,M,X,b,num)))
    print("CRT",N,J,a,num,M.bit_length(),"/",bound.bit_length(),"bits;",round(time.monotonic()-t,2),"s",flush=True)
    return dict(zip(keys,X)) if M>bound else None
def centers(m):
    return [2*m-d for d in range(math.isqrt(9*m),0,-1) if m<=d*d]
def ceiling(ms,budget):
    ks={m*m:centers(m) for m in ms}
    keys=[(n,j) for n,row in ks.items() for j in range(min(row)-1,max(row)+2)]
    t=time.monotonic()
    P=solve(keys,0,budget)
    if P is None:return
    A=solve(keys,1,max(0,budget-(time.monotonic()-t)))
    if A is None:return
    for n,row in ks.items():
        data=[]
        for k in row:
            l,c,r=[P[n,j] for j in (k-1,k,k+1)]
            tie=r-A[n,k+1];D=c*c-l*r;loss=l*tie;cap=D+loss
            assert l>0 and c>0 and 0<tie<r<=math.factorial(n)
            if D<=0:print("ACTUAL NONPOSITIVE",n,k,*map(hex,(l,c,r,D)),flush=True)
            data.append((k,S*D//(c*c),S*loss//(c*c),S*loss//cap if cap>0 else -1))
        print("ceiling",n,"centers",len(data),"ends",data[0],data[-1],"strictly decreasing columns",
              [all(x[i]>y[i] for x,y in zip(data,data[1:])) for i in [1,2,3]],flush=True)
'''
# Fix ctypes' flags keyword (its third positional parameter is the shape).
driver=driver.replace('np.int32,1,"C"','dtype=np.int32,ndim=1,flags="C_CONTIGUOUS"')
(work/"driver.py").write_text(driver)
sys.path.insert(0,str(work))
import driver as d
# RSK hook enumeration as an independent test of multiple pinned coordinates.
def parts(n,hi):
    if not n: yield ()
    for h in range(1,min(n,hi)+1):
        for v in parts(n-h,h):yield (h,)+v
keys=[(n,j) for n in (13,19) for j in range(5,11)]
from collections import defaultdict
expected=defaultdict(int)
for n in (13,19):
    for lam in parts(n,n):
        j=lam[0]
        if (n,j) not in keys:continue
        f=math.factorial(n)//math.prod(v-i+sum(y>i for y in lam[h+1:]) for h,v in enumerate(lam) for i in range(v))
        for a in range(min(4,j-(lam+(0,))[1])+1):expected[n,j,a]+=f*f
for a in range(5):
    ans=d.solve(keys,a)
    assert all(ans[n,j]==expected[n,j,a] for n,j in keys)
print("independent hook sums passed",flush=True)
d.ceiling(range(26,41),260)
```
