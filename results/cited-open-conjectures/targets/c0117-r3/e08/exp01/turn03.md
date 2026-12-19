```python
from pathlib import Path
import subprocess

Path("lis20_counts.hpp").write_text(r'''
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
using Z = mpz_class;
using V = std::vector<Z>;

// x=z^2, a=I_0(2z), b=z I_1(2z), Y_j=a^(k-j)b^j.
// (x d/dx)Y_j=(k-j)Y_{j+1}+j x Y_{j-1}.
// T_j(n)=(n!)^2 [x^n]Y_j is integral by the Bessel series.
V counts(int k, int N) {
    std::ifstream in("lis20_gessel_terms.txt");
    assert(in.good());
    std::vector<std::vector<std::pair<int,Z>>> terms;
    int col,h,j;
    Z c;
    while (in >> col >> h >> j >> c) if (col==k) {
        assert((h+j)%2==0 && j<=k);
        int e=(h+j)/2;
        if ((int)terms.size()<=e) terms.resize(e+1);
        terms[e].emplace_back(j,c);
    }
    assert(!terms.empty());
    int E=(int)terms.size()-1, M=E+2;
    std::vector<V> ring(M,V(k+1));
    V F(N+1);
    Z den=1, den2, rem;
    for (int i=1;i<=E;i++) den*=i;
    for (int n=0;n<=N+E;n++) {
        V &t=ring[n%M];
        if (!n) t[0]=1;
        else {
            const V &old=ring[(n-1)%M];
            for (int i=k;i>=0;i--) {
                if (i) mpz_mul_ui(t[i].get_mpz_t(),old[i-1].get_mpz_t(),1UL*i*n*n);
                else t[i]=0;
                if (i<k) mpz_addmul_ui(t[i].get_mpz_t(),t[i+1].get_mpz_t(),k-i);
                mpz_divexact_ui(t[i].get_mpz_t(),t[i].get_mpz_t(),n);
            }
        }
        if (n<E) continue;
        int s=n-E;
        Z &f=F[s];
        // Horner sum over shifts e, on the common scale ((s+E)!)^2.
        for (int e=0;e<=E;e++) {
            if (e) f*=1UL*(s+e)*(s+e);
            const V &tshift=ring[(s+e)%M];
            for (auto const &[i,w]:terms[e])
                mpz_addmul(f.get_mpz_t(),tshift[i].get_mpz_t(),w.get_mpz_t());
        }
        den2=den*den;
        mpz_tdiv_qr(f.get_mpz_t(),rem.get_mpz_t(),f.get_mpz_t(),den2.get_mpz_t());
        assert(rem==0 && f>0);
        den*=s+E+1;
        mpz_divexact_ui(den.get_mpz_t(),den.get_mpz_t(),s+1);
    }
    Z fact=1;
    for (int s=0;s<=std::min(N,k+1);s++) {
        if (s) fact*=s;
        assert(F[s]==fact-(s==k+1));
    }
    return F;
}
''')
Path("lis20_pilot.cpp").write_text(r'''
#include "lis20_counts.hpp"
int main() {
    V a=counts(8,17), b=counts(9,17);
    std::cout << "A(17,9)=" << b[17]-a[17] << std::endl;
    V g=counts(19,5303), f=counts(20,5303);
    auto J=[&](int s)->Z { return f[s]*f[s+2]-f[s+1]*f[s+1]; };
    auto ok=[&](int s) {
        Z j=J(s);
        return j>(160000+130321)*f[s]*g[s] && J(s+1)>144400*j;
    };
    assert(ok(5300));
    int lo=-1,hi=5300;
    while (hi-lo>1) {
        int mid=(lo+hi)/2;
        if (ok(mid)) hi=mid; else lo=mid;
    }
    std::cout << "k=20 anchor " << hi << ", at u-1/u: " << ok(hi-1) << "/" << ok(hi) << std::endl;
}
''')
from time import monotonic
start=monotonic()
subprocess.run(["g++","-O2","-std=c++17","lis20_pilot.cpp","-lgmpxx","-lgmp","-o","lis20_pilot"],check=True)
subprocess.run(["./lis20_pilot"],check=True)
print("seconds",round(monotonic()-start,2))
```
