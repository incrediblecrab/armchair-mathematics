```python
from decimal import Decimal, getcontext
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import prevprime

def offset(m):
    x = Fraction(m-1, m+1)
    lo = 2*sum(x**i/i for i in range(1, 96, 2))
    hi = lo + 2*x**97/(97*(1-x*x))
    d = 0
    while 16*(d+1)**3 <= 9*m**3*lo**2:
        d += 1
    assert 9*m**3*hi**2 < 16*(d+1)**3
    return d

# Accelerate radial Toda at a fixed j. Put sigma=z-z F_j'/F_j.
# By (2.47), sigma'=beta_j^2. The norm derivative preceding (2.54)
# and the Szego identity give beta'_j(t)=(1-beta_j^2)(beta_{j-1}-beta_{j+1}).
# Eliminate beta_{j-1} from the finite boundary identity in the proof
# of (2.54) using this derivative and (3.2), with z=t^2. This gives
# (z sigma'')^2 = sigma' [j^2 sigma' + 4(1-sigma')(sigma-z sigma')].
# Differentiate, cancel sigma'', and take coefficients. For S=[z^u]sigma:
# u((u-1)^2-j^2) S = (6-4u)[z^(u-1)]sigma
#                       + [z^u](6(z sigma')^2 - 2u sigma^2).
# The first missing permutation at size j+1 gives the nonzero seed.
src = r"""
#include <cstdint>
#include <vector>
#include <iostream>
using namespace std;
using I=int64_t;
using V=vector<int>;
int main() {
    int n,k,p;
    while(cin>>n>>k>>p) {
        if(p>=(1<<24) || n>16000 || p<=n+k) return 1;
        V inv(n+k+1);
        inv[1]=1;
        for(int i=2;i<=n+k;i++) inv[i]=p-I(p/i)*inv[p%i]%p;
        int previous=0;
        for(int j=k-2;j<=k+1;j++) {
            V s(n+1), ds(n+1), rs(n+1), rd(n+1), f(n+1);
            I q=1;
            for(int i=1;i<=j;i++) q=q*inv[i]%p;
            int h=j+1;
            f[0]=1;
            for(int u=1;u<=n;u++) {
                int v=0;
                if(u==h) v=q*q%p*inv[h]%p;
                if(u>h) {
                    I x=0,y=0;
                    for(int i=h;i<=(u-1)/2;i++) {
                        int a=n-u+i;
                        x+=I(s[i])*rs[a];
                        y+=I(ds[i])*rd[a];
                    }
                    x=2*(x%p); y=2*(y%p);
                    if(!(u&1)) {
                        x+=I(s[u/2])*s[u/2];
                        y+=I(ds[u/2])*ds[u/2];
                    }
                    I num=((6-4LL*u)*s[u-1]+6*(y%p)-2LL*u*(x%p))%p;
                    if(num<0) num+=p;
                    v=num*inv[u]%p*inv[u-1-j]%p*inv[u-1+j]%p;
                }
                rs[n-u]=s[u]=v;
                rd[n-u]=ds[u]=I(u)*v%p;
                I z=0;
                for(int i=0;i<=u-h;i++) z+=I(f[i])*rs[n-u+i];
                f[u]=(f[u-1]+p-z%p)*inv[u]%p;
            }
            if(j>=k-1) cout<<(f[n]+p-previous)%p<<' ';
            previous=f[n];
        }
        cout<<'\n';
    }
}
"""

getcontext().prec = 55
with TemporaryDirectory() as td:
    exe = str(Path(td)/"edge")
    run(["c++","-x","c++","-","-O3","-march=native","-std=c++17","-o",exe],
        input=src,text=True,check=True)
    for m in (2,3,4):
        t = monotonic()
        n,k = m**6,2*m**3+offset(m)
        bound = factorial(n)
        primes,prod,p = [],1,2**24
        while prod<=bound:
            p=int(prevprime(p))
            primes.append(p)
            prod*=p
        rows=run([exe],input="".join(f"{n} {k} {p}\n" for p in primes),
                 text=True,capture_output=True,check=True).stdout.splitlines()
        assert len(rows)==len(primes)
        A,M=[0]*3,1
        for p,row in zip(primes,rows):
            v=list(map(int,row.split()))
            assert len(v)==3
            scale,iv=pow(bound,2,p),pow(M,-1,p)
            for i in range(3):
                A[i]+=M*((v[i]*scale-A[i])*iv%p)
            M*=p
        assert M>bound and min(A)>0 and sum(A)<=bound
        a,b,c=A
        D=b*b-a*c
        gap=10**24*D//(a*c)
        if m in (2,3):
            assert gap=={2:243275056228017824669489,3:86264911974629581508179}[m]
        C=(Decimal(b*b)/Decimal(a*c)).ln()
        s=(3*Decimal(m).ln()/4)**(Decimal(2)/3)
        print("m,n,k =",m,n,k,"primes =",len(primes),"seconds =",round(monotonic()-t,2))
        print("floor(10^24 D/(ac)) =",gap,"floor(10^24 D/(n!)^2) =",10**24*D//bound**2)
        print("floor(10^24 P/n!) =",[10**24*v//bound for v in A])
        print("C =",C,"scaled =",m*m*s.sqrt()*C,flush=True)
        print("sha256(abs(D) unsigned big endian) =",
              sha256(abs(D).to_bytes((abs(D).bit_length()+7)//8,"big")).hexdigest(),flush=True)
        if D<0:
            print("COUNTS (hex)",*(hex(v) for v in A),"D",hex(D))
```
