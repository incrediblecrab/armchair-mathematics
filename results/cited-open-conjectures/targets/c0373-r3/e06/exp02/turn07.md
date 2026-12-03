```python
from pathlib import Path
from subprocess import run, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory

# Test the whole lower half around the next stopping-depth transition.
# Also certify n*K_j/2^j > c(k/n) site by site using rational bounds
# on the exponential, rather than treating rounded logarithms as signs.
src = r"""
#include <gmpxx.h>
#include <cstdlib>
#include <iostream>
#include <vector>
using Z=mpz_class;
using I=long;
const Z unit=Z(1)<<96;
Z up_square(const Z &x){return (x*x+unit-1)>>96;}
Z down_square(const Z &x){return (x*x)>>96;}
void divide(Z &x,I d){
    if(d<=0 || !mpz_divisible_ui_p(x.get_mpz_t(),d)) std::abort();
    mpz_divexact_ui(x.get_mpz_t(),x.get_mpz_t(),d);
}
void addprod(Z &s,const Z &x,const Z &y){
    mpz_addmul(s.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
}
Z binom(I n,I k){Z z; mpz_bin_uiui(z.get_mpz_t(),n,k); return z;}
int main(){
    std::vector<I> ns={432,600,768,798,799,800,801,802,803,804,840,960};
    I N=ns.back(),J=9,H=N/2+J+1;
    std::vector<std::vector<Z>> sq(N+1),W(ns.size()),P(ns.size(),{Z(0)});
    std::vector<Z> last(ns.size());
    for(I m=0;m<=N;m++){
        Z c=1;
        sq[m].push_back(c);
        for(I i=1;i<=m/2;i++){
            c*=m+1-i; divide(c,i); sq[m].emplace_back(c*c);
        }
    }
    for(I a=0;a<(I)ns.size();a++){
        I n=ns[a];
        W[a].resize(n+1); mpz_fac_ui(W[a][0].get_mpz_t(),n);
        for(I m=1;m<=n;m++){
            W[a][m]=W[a][m-1]*(n-m+1);
            divide(W[a][m],m*m);
        }
    }
    // Factorial-scaled normalized Gessel recurrence, independently
    // checked against unnormalized determinants in the earlier runs.
    for(I h=1;h<=H;h++){
        std::vector<Z> f(N+1),g(N+1);
        f[h+1]=h+1; g[h+1]=-1;
        Z s,v,x,y,z;
        for(I m=h+2;m<=N;m++){
            s=f[m-1]*(-m*m*(4*m-6)); v=0;
            for(I i=h+1;i<(m+1)/2;i++){
                I l=m-i;
                z=sq[m][i]*f[i]; x=z*f[l];
                mpz_addmul_ui(s.get_mpz_t(),x.get_mpz_t(),12*i*l-4*m);
                addprod(v,z,g[l]); y=sq[m][i]*g[i]; addprod(v,y,f[l]);
            }
            I i=m/2;
            if(2*i==m && i>h){
                z=sq[m][i]*f[i]; x=z*f[i];
                mpz_addmul_ui(s.get_mpz_t(),x.get_mpz_t(),6*i*i-2*m);
                addprod(v,z,g[i]);
            }
            divide(s,m*((m-1)*(m-1)-h*h)); f[m]=s;
            v=-v-s; divide(v,m); g[m]=v;
        }
        for(I a=0;a<(I)ns.size();a++){
            I n=ns[a];
            if(h>n/2+J+1) continue;
            Z u=W[a][0];
            for(I m=h+1;m<=n;m++) addprod(u,W[a][m],g[m]);
            Z p=u-last[a];
            if(p<=0 || u>W[a][0]) std::abort();
            if(h==1 && p!=1) std::abort();
            if(h==2 && (p+1)*(n+1)!=binom(2*n,n)) std::abort();
            P[a].push_back(p); last[a]=u;
        }
    }
    std::cout<<"n first_common_R previous_min stop_min last_min_k "
               "off_mid_depths rigorously_above below undecided"<<std::endl;
    for(I a=0;a<(I)ns.size();a++){
        I n=ns[a],mid=n/2,prior=-1,off=0,above=0,below=0,undecided=0;
        std::vector<Z> row=std::move(P[a]),hi(mid+1),lo(mid+1);
        for(I k=2;k<=mid;k++){
            // x=c(k/n)/n=2/k+1/(n-k). For M=2^30,
            // (1+x/M)^M <= exp(x) <= (1-x/M)^(-M).
            Z num=2*n-k, base=Z(k*(n-k))<<30;
            lo[k]=unit*(base+num)/base;
            hi[k]=(unit*base+base-num-1)/(base-num);
            for(I r=0;r<30;r++){
                lo[k]=down_square(lo[k]); hi[k]=up_square(hi[k]);
            }
        }
        for(I j=0;j<=J;j++){
            I best=-1,bk=-1;
            Z ba,bb;
            std::vector<Z> nxt(row.size()-1);
            for(I k=(I)row.size()-2;k>=1;k--){
                Z A=row[k]*row[k],B=row[k-1]*row[k+1];
                nxt[k]=A-B;
                if(nxt[k]<0){
                    std::cout<<"ACTUAL NEGATIVE n k depth floor(1e6*parent_rho) "
                             <<n<<" "<<k<<" "<<j+1<<" "<<Z(1000000*A/B)<<std::endl;
                    return 0;
                }
                if(k>mid || !B.get_mpz_t()->_mp_size) continue;
                Z scaled=A<<96;
                if(scaled>hi[k]*B) above++;
                else if(scaled<lo[k]*B){
                    if(!below) std::cout<<"first below prediction n k j "
                                        <<n<<" "<<k<<" "<<j<<std::endl;
                    below++;
                }else undecided++;
                lo[k]=down_square(lo[k]); hi[k]=up_square(hi[k]);
                Z X=1000000*A;
                if(best>=0 && X>=(best+1)*B) continue;
                Z q=X/B;
                if(best<0 || q<best || (q==best && A*bb<ba*B)){
                    best=q.get_si();bk=k;ba=A;bb=B;
                }
            }
            off+=(bk!=mid);
            if(best>=2618034 || (best==2618033 && (2*ba-3*bb)*(2*ba-3*bb)>=5*bb*bb)){
                std::cout<<n<<" "<<j<<" "<<prior<<" "<<best<<" "<<bk<<" "<<off
                         <<" "<<above<<" "<<below<<" "<<undecided<<std::endl;
                if(n==432 && !(j==7 && best==5992883)) std::abort();
                break;
            }
            if(j==J) std::cout<<"MISS "<<n<<" "<<best<<std::endl;
            prior=best; row.swap(nxt);
        }
    }
}
"""
with TemporaryDirectory() as d:
    p, exe = Path(d)/"lower.cc", Path(d)/"lower"
    p.write_text(src.replace("!B.get_mpz_t()->_mp_size", "B==0"))
    build = run(["c++","-std=c++17","-O2",str(p),"-lgmpxx","-lgmp","-o",str(exe)],
                stderr=PIPE,text=True)
    if build.returncode:
        print(build.stderr[:1500])
    else:
        try:
            result = run([str(exe)], timeout=280)
            if result.returncode:
                print("exit",result.returncode)
        except TimeoutExpired:
            print("time budget reached; use only completed rows")
```
