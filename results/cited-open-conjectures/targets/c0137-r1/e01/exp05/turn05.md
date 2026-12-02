```python
from fractions import Fraction
from math import comb
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import sympy as s

# Test a necessary condition for a counterexample at ANY remaining p:
# can a monic factor of its trace polynomial have small degree?
R = Fraction(41, 40)
N = 192
# For t=x+1/x and u=x^p+x^(-p), every root satisfies (2t-1)(2u-1)=1.
# The two unit roots of 2x^2-x+2 are separated by sqrt(15)/2 > 3/2.
# For |x|=r>=R, |2t-1| >= (3/2)(1-1/r), |2u-1| >= 2(r^p-r^-p)-1.
lower = Fraction(3, 2)*(1-1/R)*(2*(R**127-R**-127)-1)
assert lower > 1
print("uniform root annulus for all p>=127:", 1/R, "< |x| <", R,
      "; lower bound for product exceeds", lower.numerator//lower.denominator,
      flush=True)

# For monic trace factor A of degree d, B=x^d A(x+1/x) is monic reciprocal.
# Its kth Newton sum S_k satisfies |S_k| <= d*(R^k+R^-k).
# Enumerate the first d coefficients by Newton identities, mirror them,
# then test the remaining sums. Compare the survivor count to the exact
# count of reciprocal products of cyclotomic polynomials.
source = r"""
#include <algorithm>
#include <cstdint>
#include <iostream>
using Z = int64_t;
int d, N;
Z M[200], E[20], c[32], S[200], leaves=0, survivors=0;

void enumerate(int k) {
    if (k>d) {
        ++leaves;
        const int n=2*d;
        for (int i=0;i<d;++i) c[n-i]=c[i];
        for (int i=d+1;i<=N;++i) {
            Z a=i<=n ? i*c[i] : 0;
            for (int j=1;j<=std::min(n,i-1);++j) a+=c[j]*S[i-j];
            if (a < -M[i] || a > M[i]) return;
            S[i]=-a;
        }
        ++survivors;
        return;
    }
    Z a=0;
    for (int j=1;j<k;++j) a+=c[j]*S[k-j];
    Z lo=-M[k];
    if (k%2==0) {
        // For each reciprocal pair write z=x^(k/2)+x^(-k/2).
        // Re(z^2-2)=(Re z)^2-(Im z)^2-2; sum and use Cauchy-Schwarz.
        Z b=S[k/2]*S[k/2]-E[k/2];
        lo=std::max(lo,(b>=0 ? (b+d-1)/d : b/d)-2*d);
    }
    Z first=lo+((-a-lo)%k+k)%k;
    for (Z v=first;v<=M[k];v+=k) {
        S[k]=v;
        c[k]=(-a-v)/k;
        enumerate(k+1);
    }
}
int main() {
    std::cin>>d>>N;
    for (int k=1;k<=N;++k) std::cin>>M[k];
    for (int j=1;j<=d/2;++j) std::cin>>E[j];
    c[0]=1;
    enumerate(1);
    std::cout<<leaves<<" "<<survivors<<"\n";
}
"""

def cyclotomic_count(d):
    n = 2*d
    ways = [1] + [0]*n
    # phi(j)>=sqrt(j/2). Phi_1 must have even exponent for constant +1.
    for j in range(1, 2*n*n+1):
        w = 2 if j == 1 else int(s.totient(j))
        for k in range(w, n+1):
            ways[k] += ways[k-w]
    return ways[n]

deadline = time.monotonic() + 260
with tempfile.TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / "newton_sieve")
    subprocess.run([shutil.which("c++"), "-std=c++14", "-O3", "-x", "c++",
                    "-", "-o", exe], input=source, text=True, check=True)
    for d in (2, 4, 6, 8, 10):
        M = [int(d*(R**k+R**-k)) for k in range(1, N+1)]
        E = [int(d*d*(R**j-R**-j)**2) for j in range(1, d//2+1)]
        # Newton's recurrence majorized with |S_k|<=max(M[:d])
        # bounds each generated coefficient by the following binomial.
        assert comb(max(M[:d])+d, d)*(2*d+1)*(max(M)+2*d) < 2**62
        args = " ".join(map(str, [d, N, *M, *E]))
        try:
            run = subprocess.run([exe], input=args, text=True, capture_output=True,
                                 timeout=max(1, deadline-time.monotonic()), check=True)
        except subprocess.TimeoutExpired:
            print("degree not completed:", d, flush=True)
            break
        leaves, survivors = map(int, run.stdout.split())
        known = cyclotomic_count(d)
        print("monic trace degree", d, "prefixes", leaves,
              "power-sum survivors", survivors, "cyclotomic products", known,
              "noncyclotomic survivors", survivors-known, flush=True)
        assert survivors >= known
```
