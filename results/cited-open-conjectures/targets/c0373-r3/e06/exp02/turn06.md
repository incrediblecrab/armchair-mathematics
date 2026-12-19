```python
from pathlib import Path
from subprocess import run, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic

# Compare the strictly lower ray 199/400 with 1/2 at nearly critical
# depths. Both have exact Gessel counts; no surrogate signs are used.
src = r"""
#include <gmpxx.h>
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <map>
#include <vector>
using Z=mpz_class;
using I=long;

Z choose(I n,I k){ Z v; mpz_bin_uiui(v.get_mpz_t(),n,k); return v; }
Z fac(I n){ Z v; mpz_fac_ui(v.get_mpz_t(),n); return v; }
Z weight(I n,I m){ Z c=choose(n,m); return c*c*fac(n-m); }
void divide(Z &v,I d){
    if(d<=0 || !mpz_divisible_ui_p(v.get_mpz_t(),d)) std::abort();
    mpz_divexact_ui(v.get_mpz_t(),v.get_mpz_t(),d);
}
struct Gessel {
    I n; Z total;
    std::map<I,Z> centers,weights,counts;
    explicit Gessel(I N): n(N),total(fac(N)) {}
    const Z& cdf(I h){
        if(counts.count(h)) return counts.at(h);
        I s=h+1;
        if(n>=3*s || s>n) std::abort();
        // Linear part of the normalized Gessel recurrence:
        // g0[m]=(-1)^(m-h) C(2m-2,m-h-1), m>=s.
        Z term=-weight(n,s), ans=total+term;
        for(I m=s+1;m<=n;m++){
            term*=-(n-m+1)*(2*m-2)*(2*m-3);
            divide(term,m*m*(m-1-h)*(m-1+h));
            ans+=term;
        }
        // Restore the full nonlinear recurrence. In every convolution
        // i+l=m, i,l>=s imply i,l<2s, so both factors are exactly
        // linear (F[i]=-i*g0[i]). df tracks F[m]-F0[m].
        if(2*s<=n){
            std::vector<Z> g(n-2*s+1);
            g[0]=-1;
            for(I m=s+1;m<=n-s;m++){
                g[m-s]=g[m-s-1]*(-(2*m-2)*(2*m-3));
                divide(g[m-s],(m-1-h)*(m-1+h));
            }
            Z df=0;
            for(I m=2*s;m<=n;m++){
                Z t=df*(-m*m*(4*m-6)), v=0;
                if(!centers.count(m)) centers[m]=choose(m,m/2);
                Z c=centers[m];
                for(I i=m/2;i>=s;i--){
                    I l=m-i;
                    Z product=c*c*g[i-s]*g[l-s];
                    t+=product*(i*l*(i==l ? 6*i*i-2*m : 12*i*l-4*m));
                    v-=product*(i==l ? i : m);
                    if(i>s){ c*=i; divide(c,l+1); }
                }
                divide(t,m*((m-1)*(m-1)-h*h)); df=t;
                Z dg=-df-v; divide(dg,m);
                if(!weights.count(m)) weights[m]=weight(n,m);
                ans+=weights[m]*dg;
            }
        }
        if(ans<=0 || ans>total) std::abort();
        return counts.emplace(h,std::move(ans)).first->second;
    }
};
int main(int argc,char**argv){
    I n=std::atol(argv[1]);
    Gessel det(n);
    I J=0;
    while(6L*(1L<<J)<n) ++J;
    std::vector<I> ks={n/2};
    if(n%400==0) ks.insert(ks.begin(),199*n/400);
    for(I k:ks){
        I lo=k-J-1,first=-1,previous=-1,initial=-1;
        std::vector<Z> row;
        for(I h=lo;h<=k+J+1;h++){
            Z p=det.cdf(h)-det.cdf(h-1);
            if(p<=0 || p>det.total) std::abort();
            row.push_back(std::move(p));
        }
        for(I j=0;j<=J;j++){
            I i=k-lo;
            Z A=row[i]*row[i], B=row[i-1]*row[i+1];
            Z million=1000000*A/B;
            I q=million.get_si();
            if(j==0) initial=q;
            bool ok=q>=2618034 || (q==2618033 &&
                        (2*A-3*B)*(2*A-3*B)>=5*B*B);
            if(ok || j==J){
                first=ok?j:-1;
                signed long ea,eb;
                double va=mpz_get_d_2exp(&ea,A.get_mpz_t());
                double vb=mpz_get_d_2exp(&eb,B.get_mpz_t());
                double scaled=n*(std::log(va/vb)+(ea-eb)*std::log(2.0))/(1L<<j);
                std::cout<<n<<" "<<k<<" "<<first<<" "<<initial<<" "<<previous
                         <<" "<<q<<" "<<std::fixed<<std::setprecision(7)<<scaled
                         <<" "<<(2.0*n/k+1.0*n/(n-k))<<std::endl;
                if(n==432 && !(j==7 && q==5992883)) std::abort();
                break;
            }
            previous=q;
            std::vector<Z> next;
            for(I l=1;l+1<(I)row.size();l++){
                Z a=row[l]*row[l], b=row[l-1]*row[l+1];
                if(a<b){
                    std::cout<<"EXACT NEGATIVE n,k,depth "<<n<<" "<<lo+l<<" "<<j+1
                             <<" parent floor(1e6*A/B) "<<Z(1000000*a/b)<<std::endl;
                    return 9;
                }
                next.emplace_back(a-b);
            }
            row.swap(next); ++lo;
        }
    }
}
"""
start = monotonic()
with TemporaryDirectory() as d:
    p, exe = Path(d)/"rays.cc", Path(d)/"rays"
    p.write_text(src)
    build = run(["c++","-std=c++17","-O2",str(p),"-lgmpxx","-lgmp","-o",str(exe)],
                stderr=PIPE,text=True)
    if build.returncode:
        print(build.stderr[:1500])
        raise SystemExit
    print("n k first_R micro_rho0 micro_rho_prev micro_rho_stop n*Kstop/2^j c",
          flush=True)
    for n in (432,800,1600,3200,6400):
        try:
            result = run([str(exe),str(n)],timeout=max(1,279-(monotonic()-start)))
        except TimeoutExpired:
            print("time budget at n =",n,flush=True)
            break
        if result.returncode:
            print("exit",result.returncode,"at n =",n,flush=True)
            break
        print("seconds through",n,round(monotonic()-start,1),flush=True)
```
