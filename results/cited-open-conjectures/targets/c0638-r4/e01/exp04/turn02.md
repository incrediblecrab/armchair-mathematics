```python
from ctypes.util import find_library
from decimal import Decimal, getcontext
from fractions import Fraction
from math import factorial
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import prevprime

def offset(m):
    u = Fraction(m-1, m+1)
    lo = 2*sum(u**i/i for i in range(1, 96, 2))
    hi = lo + 2*u**97/(97*(1-u*u))
    d = 0
    while 16*(d+1)**3 <= 9*m**3*lo**2:
        d += 1
    assert 9*m**3*hi**2 < 16*(d+1)**3
    return d

src = r"""
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I = int64_t;
using V = vector<int32_t>;
int main() {
    int n,k,p;
    while(cin>>n>>k>>p) {
        int N=n+k;
        if (p >= (1<<25) || N>=2048 || p<=N) return 1;
        V a(N+1), b(N+1), inv(N+1);
        a[0]=b[0]=inv[1]=1;
        for(int i=1;i<=N;i++) {
            if(i>1) inv[i]=p-I(p/i)*inv[p%i]%p;
            b[i]=I(b[i-1])*inv[i]%p*inv[i]%p;
        }
        for(int j=1;j<=k;j++) {
            int M=b.size()-1;
            V c(M), u(M+1), ru(M+1), rv(M+1), ra(M+1);
            for(int i=0;i<=M;i++) {
                ru[M-i]=u[i]=I(i)*b[i]%p;
                rv[M-i]=I(i)*u[i]%p;
                ra[M-i]=i?a[i]:0;
            }
            for(int d=0;d<M;d++) {
                I t=0;
                for(int i=0;i<=d;i++) {
                    int h=M-d-1+i;
                    t+=I(b[i])*rv[h]-I(u[i])*ru[h]-I(c[i])*ra[h+1];
                }
                t%=p;
                c[d]=t<0?t+p:t;
            }
            if(c[0]!=1 || (j+1<=n && (I(c[j+1])*(j+1))%p!=c[j]))
                return 2;
            if(j>=k-2) cout<<(c[n]-b[n]+p)%p<<' ';
            a.swap(b); b.swap(c);
        }
        cout<<'\n';
    }
}
"""

getcontext().prec = 50
with TemporaryDirectory() as td:
    exe = str(Path(td)/"toda")
    run([which("c++"), "-std=c++17", "-O3", "-march=native", "-x", "c++",
         "-", "-o", exe], input=src, text=True, check=True)
    for m in (2,3):
        start = monotonic()
        n, k = m**6, 2*m**3+offset(m)
        bound = factorial(n)
        primes, prod, p = [], 1, 2**25
        while prod <= bound:
            p = int(prevprime(p))
            primes.append(p)
            prod *= p
        rows = run([exe], input="".join(f"{n} {k} {p}\n" for p in primes),
                   text=True, capture_output=True, check=True).stdout.splitlines()
        assert len(rows)==len(primes)
        A, M = [0]*3, 1
        for p,row in zip(primes, rows):
            vals = list(map(int,row.split()))
            assert len(vals)==3
            scale, inv = pow(bound,2,p), pow(M,-1,p)
            for i,v in enumerate(vals):
                A[i] += M*((v*scale-A[i])*inv % p)
            M *= p
        a,b,c = A
        assert M>bound and min(A)>0 and sum(A)<=bound
        D = b*b-a*c
        if m==2:
            assert D==402256872277693982118869956343331335406705929484783044390597678056762020827874416311306246519532456283316441899230275484156498128929160365788489621107960663008585563674792920
        C = (Decimal(b*b)/Decimal(a*c)).ln()
        s = (Decimal(3)*Decimal(m).ln()/4)**(Decimal(2)/3)
        print("m,n,k =",m,n,k, "primes =",len(primes),"seconds =",round(monotonic()-start,2))
        print("floor(10^24 D/(a*c)) =",10**24*D//(a*c),
              "floor(10^24 D/(n!)^2) =",10**24*D//bound**2)
        print("C =", C, "scaled =",m*m*s.sqrt()*C, flush=True)
        if D<0:
            print("COUNTS", *A, "D", D)
print("Native libraries:", {x:find_library(x) for x in ("flint","gmp","gmpxx","ntl","pari","fftw3")})
```
