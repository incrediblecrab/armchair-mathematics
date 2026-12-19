```python
from pathlib import Path
from subprocess import run, PIPE
from tempfile import TemporaryDirectory

# On fixed lower rays, find the most stringent false-positive candidates:
# the surrogate first fails at the center only AFTER one or more positive
# L steps on its entire dependency stencil. These are leads, not witnesses.
src = r"""
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <vector>
using Z=mpz_class;
using I=long;
void divexact(Z &x,I d){
    if(d<=0 || !mpz_divisible_ui_p(x.get_mpz_t(),d)) std::abort();
    mpz_divexact_ui(x.get_mpz_t(),x.get_mpz_t(),d);
}
Z shifted(I n,I k){
    Z c,f;
    mpz_bin_uiui(c.get_mpz_t(),n,k);
    mpz_fac_ui(f.get_mpz_t(),n-k);
    Z term=c*c*f, ans=term;
    for(I d=k;d<n;d++){
        term*=-(n-d)*(2*d)*(2*d+1);
        divexact(term,(d+1)*(d+1)*(d+1-k)*(d+k));
        ans+=term;
    }
    if(ans<=0) std::abort();
    return ans;
}
int main(){
    const I J=7;
    // t/b = k^2/n; the scan crosses the LIS edge t/b=4 when in budget.
    for(I b:{8,10,12,16,20,24,28,32}){
        std::vector<I> hist(J+1),last_t(J+1),last_q(J+1);
        I total=0;
        for(I t=2*b; t<=6*b && b*t<=2400; t++){
            I k=t,n=b*t;
            std::vector<Z> r;
            for(I h=k-J;h<=k+J;h++) r.push_back(shifted(n,h));
            I depth=0, q=-1;
            for(I j=1;j<=J;j++){
                I i=r.size()/2;
                if(r[i-1]<=0 || r[i]<=0 || r[i+1]<=0) break;
                Z A=r[i]*r[i], B=r[i-1]*r[i+1];
                if(A<B){
                    depth=j; q=Z(1000000*A/B).get_si();
                    break;
                }
                // Above 3 the center cannot be the FIRST failure in its
                // dependency cone later, since 3 exceeds the invariant R.
                if(A>=3*B || i==1) break;
                std::vector<Z> next(r.size()-2);
                for(I l=1;l+1<(I)r.size();l++){
                    // Invalid ancestry is carried forward, never mistaken
                    // for a newly witnessed negative.
                    if(r[l-1]<=0 || r[l]<=0 || r[l+1]<=0) next[l-1]=-1;
                    else next[l-1]=r[l]*r[l]-r[l-1]*r[l+1];
                }
                r.swap(next);
            }
            hist[depth]++; total++;
            if(depth){last_t[depth]=t;last_q[depth]=q;}
        }
        std::cout<<"b="<<b<<" sites="<<total
                 <<" qualifying surrogate failures (depth:count,last_n,last_k,parent_micro_rho)";
        for(I j=1;j<=J;j++) if(hist[j])
            std::cout<<" "<<j<<":"<<hist[j]<<","<<b*last_t[j]<<","
                     <<last_t[j]<<","<<last_q[j];
        std::cout<<std::endl;
    }
}
"""
with TemporaryDirectory() as d:
    p, exe = Path(d)/"screen.cc", Path(d)/"screen"
    p.write_text(src)
    build = run(["c++","-std=c++17","-O2",str(p),"-lgmpxx","-lgmp","-o",str(exe)],
                stderr=PIPE,text=True)
    if build.returncode:
        print(build.stderr[:1500])
    else:
        run([str(exe)],check=True,timeout=275)
```
