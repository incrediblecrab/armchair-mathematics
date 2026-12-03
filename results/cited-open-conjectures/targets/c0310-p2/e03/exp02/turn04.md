```python
import os
import subprocess
import tempfile

source = r"""
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <iostream>
#include <vector>
using Z = mpz_class;
using V = std::vector<Z>;

Z fact(int n) { Z x; mpz_fac_ui(x.get_mpz_t(), n); return x; }

void divide(Z& x, unsigned long m) {
    mpz_divexact_ui(x.get_mpz_t(), x.get_mpz_t(), m);
}

// Multiply an even-degree palindrome by A + B*t + A*t^2,
// storing degrees 0 through the center, in place.
void pair_step(V& p, int j, long A, long B) {
    p[j+1] = B*p[j];
    if (j) p[j+1] += (2*A)*p[j-1];
    for (int k=j; k>=1; --k) {
        p[k] *= A;
        p[k] += B*p[k-1];
        if (k>=2) p[k] += A*p[k-2];
    }
    p[0] *= A;
}

bool finish(int n, V& samples) {
    int D=n*(2*n-1), d=D/2, e=D%2;
    Z E=1, p0=1;
    for (int i=0;i<n;++i) {
        E *= fact(i)*fact(n+i);
        p0 *= fact(n+2*i);
    }
    for (int i=0;i<=d+1;++i) {
        samples[i] *= E;
        if (e) {
            assert(mpz_divisible_ui_p(samples[i].get_mpz_t(),2*i+1));
            divide(samples[i],2*i+1);
        }
    }
    Z holdout=samples[d+1];
    V w(d+1), u(d+1), c(d+1), p(d+1);
    w[0]=samples[0];
    for (long j=1;j<=d;++j) {
        for (long i=0;i<=d-j;++i) {
            samples[i]=samples[i+1]-samples[i];
            divide(samples[i],j*(2*i+j+1));
        }
        w[j]=samples[0];
    }
    u[0]=w[d];
    for (long j=d-1;j>=0;--j) {
        long z=j*(j+1);
        for (int k=d-j;k>=1;--k) u[k]=u[k-1]-z*u[k];
        u[0]=w[j]-z*u[0];
    }
    Z check=0;
    for (int k=d;k>=0;--k) check=check*((long)(d+2)*(d+1))+u[k];
    assert(check==holdout);

    c[0]=u[0];
    for (int j=0;j<d;++j) {
        pair_step(c,j,1,-2);
        c[j+1]+=u[j+1];
    }
    if (e) for (int k=d;k>=1;--k) c[k]+=c[k-1];

    p[0]=1;
    int j=0, linear=0;
    Z scalar=1;
    for (int i=0;i<n;++i) {
        int m=n+2*i;
        for (long h=1;h<=m/2;++h) {
            long l=m+1-h;
            pair_step(p,j++,h*l,h*h+l*l);
        }
        if (m%2) { ++linear; scalar*=(m+1)/2; }
    }
    for (int i=0;i<linear/2;++i) pair_step(p,j++,1,2);
    if (linear%2) for (int k=d;k>=1;--k) p[k]+=p[k-1];
    for (auto& x:p) x*=scalar;
    assert(j==d && p[0]==p0 && c[0]==E);

    // Independent check at (1,1) by ordinary integer condensation.
    V a(2*n+1,1), b(2*n+1);
    for (int i=0;i<2*n-1;++i)
        mpz_ui_pow_ui(b[i].get_mpz_t(),n+i+1,n+i);
    for (int r=2;r<=n;++r) {
        for (int i=0;i<=2*(n-r);++i) {
            Z t=b[i]*b[i+2]-b[i+1]*b[i+1];
            mpz_divexact(a[i].get_mpz_t(),t.get_mpz_t(),a[i+2].get_mpz_t());
        }
        a.swap(b);
    }
    Z total=0;
    for (auto& x:c) total+=2*x;
    if (!e) total-=c[d];
    assert(total==b[0]);
    if (n==3) assert(c[3]==81246240 && c[7]==Z("2675140622"));

    int above=0, positive=0;
    for (int k=0;k<=d;++k) {
        if (c[k]<0) {
            std::cout<<"NEGATIVE N,D,k,c "<<n<<" "<<D<<" "<<k<<" "<<c[k]<<std::endl;
            return false;
        }
        positive+=(c[k]>0)*(k==D-k?1:2);
        above+=(c[k]*p0>E*p[k]);
    }
    std::cout<<"N,D "<<n<<","<<D<<" positive "<<positive<<"/"<<D+1
             <<" interior ratios strictly above edge "<<above<<"/"<<d
             <<" floor(10^6 R_k/R_edge)";
    for (int k:{D/4,d}) std::cout<<" "<<Z((1000000*c[k]*p0)/(p[k]*E));
    std::cout<<std::endl;
    return true;
}

bool batch(std::vector<int> ns, double budget) {
    auto tic=std::chrono::steady_clock::now();
    int M=ns.back();
    std::vector<V> vals(M+1);
    std::vector<bool> want(M+1,false);
    for (int n:ns) want[n]=true;
    int first=0;
    V old(3*M+2),cur(3*M+2);
    for (long v=1;first<(int)ns.size();++v) {
        int B=ns[first], L=3*M-1-B;
        for (int i=0;i<L;++i) {
            old[i]=1;
            int m=B+i;
            mpz_bin_uiui(cur[i].get_mpz_t(),(m+1)*v-1,m);
        }
        Z t,y;
        for (int r=2;r<=M;++r) {
            for (int i=0;i<L-2*(r-1);++i) {
                int s=B+i;
                t=cur[i]*cur[i+2]; t*=s+r;
                y=cur[i+1]*cur[i+1];
                mpz_submul_ui(t.get_mpz_t(),y.get_mpz_t(),s+1);
                divide(t,r-1);
                assert(old[i+2]!=0);
                mpz_divexact(old[i].get_mpz_t(),t.get_mpz_t(),old[i+2].get_mpz_t());
            }
            cur.swap(old);
            if (r>=B && want[r]) vals[r].push_back(cur[r-B]);
        }
        if (v==B*(2*B-1)/2+2) {
            if (!finish(B,vals[B])) return false;
            V().swap(vals[B]);
            ++first;
        }
        if (std::chrono::duration<double>(std::chrono::steady_clock::now()-tic).count()>budget)
            break;
    }
    return true;
}
int main() {
    if (!batch({3},10)) return 0;
    batch({25,27,29,31,33,34,35,37,38,39,40,41},265);
}
"""
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "sgs")
    subprocess.run(["c++", "-O3", "-std=c++14", "-x", "c++", "-", "-o", exe,
                    "-lgmpxx", "-lgmp"], input=source, text=True, check=True)
    subprocess.run([exe], check=True)
```
