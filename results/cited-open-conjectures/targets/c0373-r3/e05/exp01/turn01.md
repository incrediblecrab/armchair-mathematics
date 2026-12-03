```python
import ctypes.util
import importlib.util
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

# The native kernel uses GMP integers; there is no floating-point arithmetic.
src = r"""
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using V = std::vector<Z>;
constexpr int N = 400, T = 800;

void add3(Z& out, const Z& a, const Z& b, const Z& w, Z& tmp, bool sub=false) {
    mpz_mul(tmp.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    if (sub) mpz_submul(out.get_mpz_t(), tmp.get_mpz_t(), w.get_mpz_t());
    else     mpz_addmul(out.get_mpz_t(), tmp.get_mpz_t(), w.get_mpz_t());
}

// Common binary scale for the numerator and denominator. The discarded
// tails give rigorous intervals for the two integer cross-products.
struct Heads { uint64_t a, b; };
Heads heads(const Z& a, const Z& b, Z& tmp) {
    auto bits = std::max(mpz_sizeinbase(a.get_mpz_t(),2),
                         mpz_sizeinbase(b.get_mpz_t(),2));
    auto shift = bits > 30 ? bits - 30 : 0;
    mpz_fdiv_q_2exp(tmp.get_mpz_t(), a.get_mpz_t(), shift);
    uint64_t x = tmp.get_ui();
    mpz_fdiv_q_2exp(tmp.get_mpz_t(), b.get_mpz_t(), shift);
    return {x, tmp.get_ui()};
}
bool smaller(const Z& a, const Z& b, Heads h,
             const Z& c, const Z& d, Heads g) {
    if ((h.a+1)*(g.b+1) <= h.b*g.a) return true;
    if (h.a*g.b >= (h.b+1)*(g.a+1)) return false;
    return a*d < b*c;
}

int main() {
    V fac(T+1,1);
    for (int n=1; n<=T; ++n) fac[n]=n*fac[n-1];
    std::vector<V> bin2(T+1), deriv(T+1), restore(N+1);
    for (int m=0; m<=T; ++m) {
        bin2[m].resize(m+1);
        deriv[m].resize(m/2+1);
        if (m<=N) restore[m].resize(m+1);
        Z z=1, last=0;
        for (int i=0; i<=m; ++i) {
            bin2[m][i]=z*z;
            if (i<=m/2) {
                Z diff=z-last;
                deriv[m][i]=diff*diff;
            }
            if (m<=N) restore[m][i]=bin2[m][i]*fac[m-i];
            last=z;
            z=z*(m-i)/(i+1);
        }
    }

    // c_k[m]=(m!)^2 [x^m] E_k, E_k=exp(-x) D_k.
    // E_k=1+O(x^(k+1)), since u_k(m)=m! for m<=k.
    // E_{k+1}E_{k-1}=E_k^2+E_k(E'_k+xE''_k)-x(E'_k)^2.
    V prev(T+1), cur(T+1), nxt(T+1), delta(N+1);
    std::vector<V> P(N+1);
    for (int n=1; n<=N; ++n) P[n].resize(n+2);
    for (int m=0; m<=T; ++m) prev[m]=(m%2 ? -fac[m] : fac[m]);
    cur[0]=1; cur[1]=0;
    // From D_1=sum x^m/(m!)^2, equivalently x D_1''+D_1'=D_1.
    for (int m=1; m<T; ++m) cur[m+1]=-2*m*cur[m]-m*m*cur[m-1];

    Z tmp;
    for (int k=1; k<=N; ++k) {
        for (int j=k; j<=N; ++j) delta[j]=cur[j]-prev[j];
        for (int n=k; n<=N; ++n) {
            // Recover (n!)^2 [x^n] exp(x)(E_k-E_{k-1}).
            for (int j=k; j<=n; ++j)
                mpz_addmul(P[n][k].get_mpz_t(), restore[n][j].get_mpz_t(),
                           delta[j].get_mpz_t());
        }
        if (k==N) break;
        nxt[0]=1;
        for (int m=1; m<=T-k; ++m) {
            Z& v=nxt[m];
            if (m<k) {v=0; continue;}
            v=0;
            int s=k+1;
            for (int i=s; 2*i<m; ++i)
                add3(v,cur[i],cur[m-i],bin2[m][i],tmp);
            v*=2;
            if (m%2==0 && m/2>=s)
                add3(v,cur[m/2],cur[m/2],bin2[m][m/2],tmp);
            v+=cur[m+1]+2*cur[m]-prev[m];
            // Pair i<j, i+j=m+1 in the two derivative products.
            // Their combined weight is (binom(m,i)-binom(m,i-1))^2.
            for (int i=s; 2*i<=m; ++i)
                add3(v,cur[i],cur[m+1-i],deriv[m][i],tmp);
            for (int i=k; i<=m-(k+2); ++i)
                add3(v,prev[i],nxt[m-i],bin2[m][i],tmp,true);
            if (m<=k+1 && v!=0) throw std::runtime_error("low-degree cancellation");
        }
        prev.swap(cur); cur.swap(nxt);
        if (k==100 || k==200 || k==300)
            std::cout << "reconstructed through column " << k << std::endl;
    }
    for (int n=1; n<=N; ++n) {
        Z sum=0;
        for (int k=1; k<=n; ++k) {
            if (P[n][k]<=0) throw std::runtime_error("nonpositive count");
            sum+=P[n][k];
        }
        if (sum!=fac[n] || P[n][1]!=1 || P[n][n]!=1)
            throw std::runtime_error("row check failed at n="+std::to_string(n));
    }
    std::cout << "All 400 row sums equal n!; both endpoints always 1." << std::endl;

    int start=257, last_depth=-1;
    std::string last_trace;
    for (int n=257; n<=N; ++n) {
        V a=P[n], b(n+2);
        std::ostringstream trace;
        trace << "n=" << n << " (r:k:floor(10^6 min A/B))";
        for (int r=0;; ++r) {
            int best=0;
            Z C,D,A,B;
            Heads g{0,0};
            for (int k=1; k<=n; ++k) {
                A=a[k]*a[k]; B=a[k-1]*a[k+1];
                b[k]=A-B;
                if (b[k]<0) {
                    std::cout << "NEGATIVE n=" << n << " k=" << k << " r=" << r+1
                              << "\nu=" << a[k-1] << "\nv=" << a[k]
                              << "\nw=" << a[k+1] << "\nv^2-uw=" << b[k] << std::endl;
                    return 0;
                }
                if (B==0) continue;
                Heads h=heads(A,B,tmp);
                if (!best || smaller(A,B,h,C,D,g)) {
                    C=A; D=B; g=h; best=k;
                }
            }
            if (!best) throw std::runtime_error("no finite ratio");
            Z floor6=(1000000*C)/D;
            trace << " " << r << ":" << best << ":" << floor6;
            Z t=2*C-3*D;
            if (t>=0 && t*t>=5*D*D) {
                if (r!=last_depth) {
                    if (last_depth>=0)
                        std::cout << "depth " << last_depth << ": n=" << start
                                  << ".." << n-1 << "\n" << last_trace << "\n";
                    start=n;
                    std::cout << trace.str() << std::endl;
                }
                last_depth=r; last_trace=trace.str();
                break;
            }
            a.swap(b);
        }
    }
    std::cout << "depth " << last_depth << ": n=" << start << ".." << N
              << "\n" << last_trace << "\nNo negative entry." << std::endl;
}
"""

compiler = next((p for name in ("g++", "clang++", "c++")
                 if (p := shutil.which(name))), None)
if compiler:
    with tempfile.TemporaryDirectory() as td:
        exe = Path(td) / "lis"
        build = subprocess.run(
            [compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe),
             "-lgmpxx", "-lgmp"], input=src, text=True, capture_output=True)
        if build.returncode == 0:
            subprocess.run([os.fspath(exe)], check=True)
        else:
            print(build.stderr[:2000])
else:
    print("No C++ compiler found.")
if not compiler or build.returncode:
    print("Available backends:", {m: bool(importlib.util.find_spec(m))
          for m in ("gmpy2", "flint", "numba", "cffi")},
          "libgmp:", ctypes.util.find_library("gmp"))
```
