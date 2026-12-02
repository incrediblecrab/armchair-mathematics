```python
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
from time import monotonic

# h[n] = (n!)^2 [z^n] exp(-z) f_l(z). Substitution of
# v_l(4z) = -z (log(exp(-z) f_l(z)))' in Bornemann (34)
# gives a bilinear recurrence, so only one sequence per l is needed.
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using Z = mpz_class;
using std::vector;
void addscaled(Z& acc, const Z& x, long k) {
    if (k > 0) mpz_addmul_ui(acc.get_mpz_t(), x.get_mpz_t(), k);
    if (k < 0) mpz_submul_ui(acc.get_mpz_t(), x.get_mpz_t(), -k);
}
int main(int argc, char** argv) {
    if (argc != 2 || sizeof(long) < 8) return 1;
    const int s = std::atoi(argv[1]), N = s+1;
    vector<int> targets{8,s-1,s,s+1};
    vector<Z> fac(N+1);
    fac[0]=1;
    for (int n=1;n<=N;++n) fac[n]=fac[n-1]*n;
    vector<vector<Z>> bin2(N+1);
    for (int n=0;n<=N;++n) {
        bin2[n].resize(n/2+1);
        Z b=1;
        for (int i=0;i<=n/2;++i) {
            bin2[n][i]=b*b;
            b*=n-i;
            mpz_divexact_ui(b.get_mpz_t(),b.get_mpz_t(),i+1);
        }
    }
    vector<vector<Z>> w, rows;
    for (int t:targets) {
        w.emplace_back(t+1);
        rows.emplace_back(t+1);
        for (int j=0;j<=t;++j)
            w.back()[j]=bin2[t][std::min(j,t-j)]*fac[t-j];
    }
    vector<Z> prev(targets.size());
    for (long l=1;l<=N;++l) {
        vector<Z> h(N+2);
        h[l+1]=-1;
        long j=l+1;
        Z prevlow=-2*(4*j*j-2*j), high, low, prod;
        for (long n=l+2;n<=N;++n) {
            high=0; low=0;
            for (long i=l+1;2*i<=n;++i) {
                long diff=n-2*i, t=diff*diff, mult=(diff==0 ? 1 : 2);
                prod=h[i]*h[n-i];
                prod*=bin2[n][i];
                addscaled(high,prod,mult*t*(t-2*n+1-l*l));
                addscaled(low,prod,mult*(4*t-2*n));
            }
            addscaled(high,prevlow,n*n);
            long den=2*n*n*((n-1)*(n-1)-l*l);
            if (!mpz_divisible_ui_p(high.get_mpz_t(),den)) {
                std::cerr<<"inexact division at "<<n<<","<<l<<"\n";
                return 2;
            }
            mpz_divexact_ui(h[n].get_mpz_t(),high.get_mpz_t(),den);
            h[n]=-h[n];
            addscaled(low,h[n],2*(4*n*n-2*n));
            prevlow.swap(low);
        }
        for (size_t u=0;u<targets.size();++u) {
            int n=targets[u];
            if (l>n) continue;
            Z c=fac[n];
            for (int k=l+1;k<=n;++k)
                mpz_addmul(c.get_mpz_t(),h[k].get_mpz_t(),w[u][k].get_mpz_t());
            rows[u][l]=c-prev[u];
            prev[u].swap(c);
        }
    }
    for (const auto& row:rows) {
        for (const auto& p:row) std::cout<<p.get_str(16)<<" ";
        std::cout<<"\n";
    }
}
'''

def marked(n):
    return [comb(n,k)**2*factorial(n-k) for k in range(n+1)]

def coeff(a,b,d):
    return sum(a[k]*b[d-k] for k in range(max(0,d+1-len(b)), min(len(a),d+1)))

def sign(x):
    return (x>0)-(x<0)

with TemporaryDirectory() as td:
    exe = str(Path(td)/"lis")
    run(["g++","-O3","-std=c++17","-x","c++","-","-o",exe,"-lgmpxx","-lgmp"],
        input=src, text=True, check=True)
    for s in (300,450,600,900):
        start = monotonic()
        text = run([exe,str(s)], stdout=PIPE, text=True, check=True).stdout
        small,lo,mid,hi = [[int(v,16) for v in line.split()] for line in text.splitlines()]
        assert small == [0,1,1429,14337,17557,6105,841,49,1]
        for n,row in zip((s-1,s,s+1),(lo,mid,hi)):
            assert len(row)==n+1 and min(row[1:])>0 and sum(row)==factorial(n)
            assert row[1]==1 and row[2]==comb(2*n,n)//(n+1)-1
            assert row[-2:]==[(n-1)**2,1]
        bl,bm,bh = map(marked,(s-1,s,s+1))
        for parity in (0,1):
            best = last = None
            signs = [[0,0,0] for _ in range(4)]
            for d in range(s+2-parity,3*s//2,2):
                a0,a1=coeff(mid,mid,d),coeff(lo,hi,d)
                c0,c1=coeff(bm,bm,d),coeff(bl,bh,d)
                for hist,val in zip(signs,(a1-a0,c1-c0,a1*c0-a0*c1)):
                    hist[1+sign(val)]+=1
                if last is not None:
                    signs[3][1+sign(a1*last[1]-last[0]*a0)]+=1
                if best is None or a1*best[1]<best[0]*a0:
                    best=(a1,a0,c1,c0,d)
                if a1<a0:
                    print("COUNTEREXAMPLE s,d,A1,A0,D (integers in hex):",
                          s,d,hex(a1),hex(a0),hex(a1-a0),flush=True)
                last=(a1,a0)
            a1,a0,c1,c0,d=best
            print("s,parity,d_at_min, floors(10^18*(ratio-1)) [LIS,marked],"
                  " sign histograms (-,0,+) [LIS gap,marked gap,LIS vs marked,LIS vs previous degree of parity]:",
                  s,parity,d,10**18*(a1-a0)//a0,10**18*(c1-c0)//c0,signs,flush=True)
        print("completed size",s,"seconds",round(monotonic()-start,2),flush=True)
```
