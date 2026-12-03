```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile
import time
from functools import lru_cache

import numpy as np
from sympy import isprime

# At each point of a finite-field Fourier grid, compute D and the 3r
# slot-preserving single replacements. Interpolate the signed Sylvester
# quotients. The grid exceeds the full degree bound in BOTH variables.
src = r"""
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using U = uint32_t;
using V = uint64_t;
U p;
V recip;
inline U add(U a,U b){ U c=a+b; return c>=p?c-p:c; }
inline U sub(U a,U b){ return a>=b?a-b:a+p-b; }
inline U mul(U a,U b){
    V t=V(a)*b, q=V((__uint128_t(t)*recip)>>64);
    U z=U(t-q*p); return z>=p?z-p:z;
}
U power(U a,U n){
    U y=1;
    for(;n;n>>=1,a=mul(a,a)) if(n&1)y=mul(y,a);
    return y;
}
int main(int argc,char**argv){
    int r=atoi(argv[1]), N=atoi(argv[2]);
    p=strtoul(argv[3],nullptr,10); recip=UINT64_MAX/p;
    U root=strtoul(argv[4],nullptr,10), x0=atoi(argv[5]), b0=atoi(argv[6]);
    int nt=r*(r-1)*(r-2)/6, pitch=N*N+16, d=r*(r-1)/2;
    std::vector<U> F(size_t(nt)*pitch), xs(N),bs(N),ix(N),ib(N),wi(N);
    std::vector<int> rev(N);
    xs[0]=x0; bs[0]=b0; wi[0]=ix[0]=ib[0]=1;
    U ir=power(root,p-2), xi=power(x0,p-2), bi=power(b0,p-2);
    for(int i=1;i<N;i++){
        xs[i]=mul(xs[i-1],root); bs[i]=mul(bs[i-1],root);
        wi[i]=mul(wi[i-1],ir); ix[i]=mul(ix[i-1],xi); ib[i]=mul(ib[i-1],bi);
        rev[i]=(rev[i>>1]>>1)|((i&1)*(N>>1));
    }
    for(int u=0;u<N;u++)for(int v=0;v<N;v++){
        U x=xs[u], b=bs[v], P[32], A[12][15], D=1;
        P[0]=1;
        U start=add(x,1), step=sub(1,b);
        for(int n=1;n<=2*r+4;n++,start=add(start,b)){
            U y=x,f=start;
            for(int h=1;h<n;h++,f=add(f,step))y=mul(y,f);
            P[n]=y;
        }
        for(int i=0;i<r;i++){
            for(int j=0;j<r;j++)A[i][j]=P[i+j];
            A[i][r]=P[i+r]; A[i][r+1]=P[i+r+2]; A[i][r+2]=P[i+r+5];
        }
        for(int i=0;i<r;i++){
            int h=i; while(h<r && !A[h][i])++h;
            if(h==r)return 75;  // retry the entire prime on a different coset
            if(h!=i){for(int j=i;j<r+3;j++)std::swap(A[h][j],A[i][j]); D=sub(0,D);}
            U piv=A[i][i], inv=power(piv,p-2); D=mul(D,piv);
            for(int j=i+1;j<r+3;j++)A[i][j]=mul(A[i][j],inv);
            for(int a=i+1;a<r;a++){
                U c=A[a][i];
                for(int j=i+1;j<r+3;j++)A[a][j]=sub(A[a][j],mul(c,A[i][j]));
            }
        }
        for(int i=r-1;i>=0;i--)for(int h=i+1;h<r;h++)
            for(int c=r;c<r+3;c++)A[i][c]=sub(A[i][c],mul(A[i][h],A[h][c]));
        U S[12][3];
        for(int i=0;i<r;i++)for(int c=0;c<3;c++)S[i][c]=mul(D,A[i][r+c]);
        U div=power(mul(D,D),p-2);
        int t=0;
        for(int i=0;i<r-2;i++)for(int j=i+1;j<r-1;j++){
            U co[3];
            for(int s=0;s<3;s++){
                int a=(s+1)%3,bj=(s+2)%3;
                co[s]=mul(div,sub(mul(S[i][a],S[j][bj]),mul(S[i][bj],S[j][a])));
            }
            for(int k=j+1;k<r;k++,t++){
                U z=add(add(mul(co[0],S[k][0]),mul(co[1],S[k][1])),mul(co[2],S[k][2]));
                if((3*r-6-i-j-k)&1)z=sub(0,z);
                F[size_t(t)*pitch+u*N+v]=z;
            }
        }
    }
    auto transform=[&](U *a){
        for(int i=0;i<N;i++)if(i<rev[i])std::swap(a[i],a[rev[i]]);
        for(int h=1;h<N;h*=2)for(int j=0;j<N;j+=2*h){
            int stride=N/(2*h);
            for(int k=0;k<h;k++){
                U x=a[j+k], y=mul(wi[k*stride],a[j+k+h]);
                a[j+k]=add(x,y); a[j+k+h]=sub(x,y);
            }
        }
    };
    U scale=power(U(N*N),p-2);
    int t=0;
    for(int i=0;i<r-2;i++)for(int j=i+1;j<r-1;j++)for(int k=j+1;k<r;k++,t++){
        U *f=F.data()+size_t(t)*pitch;
        for(int a=0;a<N;a++)transform(f+a*N);
        for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)std::swap(f[a*N+b],f[b*N+a]);
        for(int b=0;b<N;b++)transform(f+b*N);
        int degree=2*d+3*r+7-i-j-k;
        std::vector<U> out;
        for(int a=0;a<=degree;a++){
            U w=mul(scale,ix[a]);
            for(int b=0;2*b<=degree-a;b++)
                out.push_back(mul(mul(w,ib[b]),f[b*N+a]));
        }
        if(fwrite(out.data(),sizeof(U),out.size(),stdout)!=out.size())return 2;
    }
}
"""

def exact_det(A):
    A = [row[:] for row in A]
    prev, sign = 1, 1
    for i in range(len(A)-1):
        if not A[i][i]:
            h = next((h for h in range(i+1, len(A)) if A[h][i]), None)
            if h is None:
                return 0
            A[i], A[h] = A[h], A[i]
            sign = -sign
        pivot = A[i][i]
        for h in range(i+1, len(A)):
            c = A[h][i]
            for j in range(i+1, len(A)):
                A[h][j] = (pivot*A[h][j] - c*A[i][j]) // prev
        prev = pivot
    return sign*A[-1][-1]

def permanent(A):
    v = [0]*(1 << len(A))
    v[0] = 1
    for mask in range(1, len(v)):
        i = mask.bit_count()-1
        t = mask
        while t:
            bit = t & -t
            v[mask] += v[mask ^ bit]*A[i][bit.bit_length()-1]
            t -= bit
    return v[-1]

def moment(n, x, b):
    return x*math.prod(x+h+(n-h)*b for h in range(1,n)) if n else 1

@lru_cache(None)
def coordinates(s):
    k, b = np.array([(k,b) for k in range(s+1)
                     for b in range((s-k)//2+1)], dtype=np.int32).T
    return k, b, np.where(2*b == s-k, 1, 2)

def test(r, exe, path):
    clock = time.monotonic()
    B = tuple(range(r))
    E = (r,r+2,r+5)
    triples = list(itertools.combinations(B,3))
    Jmax = B[3:]+E
    d = sum(B)
    Smax = d+sum(Jmax)
    N = 1 << Smax.bit_length()
    # Permanent at (1,1,1) bounds the absolute value of every coefficient.
    # Jmax dominates every tested J entrywise, and P_n(1;1,1) is nondecreasing.
    bound = permanent([[moment(i+j,1,1) for j in Jmax] for i in B])
    M, p, primes = 1, (1 << 30)+1, []
    while M <= 2*bound:
        p -= N
        if isprime(p):
            primes.append(p)
            M *= p
    maps = []
    rng = np.random.default_rng(20261202+r)
    retries = 0
    for ell,p in enumerate(primes):
        g = next(i for i in itertools.count(2) if pow(i,(p-1)//2,p) != 1)
        root = pow(g,(p-1)//N,p)
        fn = os.path.join(path,f"{r}-{ell}.bin")
        while True:
            x0,b0 = map(int,rng.integers(1,p,size=2))
            with open(fn,"wb") as stream:
                ret = subprocess.run([exe,*map(str,(r,N,p,root,x0,b0))],stdout=stream)
            if ret.returncode == 0:
                break
            if ret.returncode != 75:
                ret.check_returncode()
            retries += 1
        maps.append(np.memmap(fn,dtype=np.uint32,mode="r"))
    weights = [(M//p,pow(M//p,-1,p)) for p in primes]
    pos = zero = neg = off = support_errors = 0
    smallest = sample = None
    for t,T in enumerate(triples):
        J = tuple(j for j in B if j not in T)+E
        s = d+sum(J)
        K,P,mult = coordinates(s)
        n = len(K)
        z = np.zeros(n,dtype=object)
        for p,(mi,inv),f in zip(primes,weights,maps):
            a = (np.array(f[off:off+n],dtype=np.uint64)*np.uint64(inv)) % np.uint64(p)
            z += a.astype(object)*mi
        off += n
        z %= M
        z[z > M//2] -= M
        assert min(z) >= -bound and max(z) <= bound
        assert sum(z*mult) == exact_det([[moment(i+j,1,1) for j in J] for i in B])
        if t in (0,len(triples)-1):
            value = sum(int(c)*(1 << int(k))*(3**int(b) +
                        (3**int(s-k-b) if m == 2 else 0))
                        for c,k,b,m in zip(z,K,P,mult))
            assert value == exact_det([[moment(i+j,2,3) for j in J] for i in B])
        pos += int(mult[z>0].sum())
        zero += int(mult[z==0].sum())
        neg += int(mult[z<0].sum())
        expected = (K >= r-int(J[0]==0)) & (K <= sum(J))
        support_errors += int(mult[(z>0) != expected].sum())
        if np.any(z<0):
            h = int(np.flatnonzero(z<0)[0])
            k,b = int(K[h]),int(P[h])
            print("CANDIDATE for independent verification:", B,J,(k,s-k-b,b),z[h],flush=True)
            return False
        low = min(z[z>0])
        if smallest is None or low < smallest[0]:
            h = int(np.flatnonzero(z==low)[0])
            k,b = int(K[h]),int(P[h])
            smallest = (low,T,(k,s-k-b,b))
        if not t:
            k = (r+sum(J))//2
            sample = (T,(k,s-k-5,5),z[(K==k)&(P==5)][0])
    assert all(len(f)==off for f in maps)
    print("rank",r,"minors",len(triples),"positive",pos,"zero",zero,"negative",neg,
          "support mismatches",support_errors,"CRT bits",M.bit_length(),
          "primes",len(primes),"coset retries",retries,
          "seconds",round(time.monotonic()-clock,2),flush=True)
    print("minimum (coefficient,deletions,(x,a,b) exponents):",smallest,
          "\nmixed sample (deletions,exponents,coefficient):",sample,flush=True)
    return True

with tempfile.TemporaryDirectory() as work:
    exe = os.path.join(work,"sgs_ntt")
    compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if compiler is None:
        print("No native C++ compiler; need NumPy arithmetic backend.")
    else:
        subprocess.run([compiler,"-O3","-std=c++17","-x","c++","-","-o",exe],
                       input=src.encode(),check=True)
        for r in range(8,13):
            with tempfile.TemporaryDirectory(dir=work) as path:
                if not test(r,exe,path):
                    break
```
