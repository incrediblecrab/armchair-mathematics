```python
from pathlib import Path
from subprocess import run, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory

# Resolve every depth-one surrogate failure from turn 8 using the actual
# Gessel counts and an integer L stencil. Compute G_h=e^(-x)D_h directly:
# substituting f=-xG'_h/G_h into the normalized equation gives a bilinear
# recurrence, so the two convolution sums share a single product per pair.
src = r"""
#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using Z=mpz_class;
using I=long;
const I J=5;
void divexact(Z &x,I d){
    if(d<=0 || !mpz_divisible_ui_p(x.get_mpz_t(),d)) std::abort();
    mpz_divexact_ui(x.get_mpz_t(),x.get_mpz_t(),d);
}
void accum(Z &s,const Z &x,I c){
    if(c>=0) mpz_addmul_ui(s.get_mpz_t(),x.get_mpz_t(),c);
    else mpz_submul_ui(s.get_mpz_t(),x.get_mpz_t(),-c);
}
Z shifted(I n,I k){
    Z c,f;
    mpz_bin_uiui(c.get_mpz_t(),n,k);
    mpz_fac_ui(f.get_mpz_t(),n-k);
    Z term=c*c*f,ans=term;
    for(I d=k;d<n;d++){
        term*=-(n-d)*(2*d)*(2*d+1);
        divexact(term,(d+1)*(d+1)*(d+1-k)*(d+k));
        ans+=term;
    }
    return ans;
}
struct Lead{ I b,k,sur; };
struct Stats{
    I count=0,min0=0,minN=0,minK=0,maxSur=-1,maxN=0,maxK=0,actual0=0,
      lastJ=-1,lastQ=-1,miss=0;
    std::vector<I> hist=std::vector<I>(J+1);
};
int main(){
    std::map<I,std::vector<Lead>> at;
    std::map<I,I> limit,lastN;
    std::map<I,Stats> stats;
    for(I h=1;h<=8;h++) limit[h]=8;
    for(I b:{8,10,12,16,20,24,28,32}){
        for(I k=2*b;k<=6*b && b*k<=2400;k++){
            I n=b*k;
            Z s=shifted(n,k), A=s*s, B=shifted(n,k-1)*shifted(n,k+1);
            if(A>=B) continue;
            at[n].push_back({b,k,Z(1000000*A/B).get_si()});
            lastN[b]=n;
            for(I h=k-J-2;h<=k+J+1;h++) limit[h]=std::max(n,limit[h]);
        }
    }
    I N=at.rbegin()->first,H=limit.rbegin()->first;
    std::vector<std::vector<Z>> g(H+1);
    std::vector<Z> previous(H+1);
    for(auto [h,top]:limit) g[h].resize(top+1);
    Z c,prod,s,v;
    for(I m=1;m<=N;m++){
        std::vector<Z> sq(m/2+1);
        c=1;
        for(I i=1;i<=m/2;i++){
            c*=m+1-i; divexact(c,i); sq[i]=c*c;
        }
        for(auto [h,top]:limit){
            if(m<=h || m>top) continue;
            auto &a=g[h];
            if(m==h+1){
                a[m]=-1; previous[h]=-(4*m*m-2*m);
                continue;
            }
            // a[m]=(m!)^2 [x^m]G_h. For i+l=m the paired weights
            // are d^2(d^2-2m+1-h^2) and 4d^2-2m, d=l-i.
            s=previous[h]*(-m*m); v=0;
            for(I i=h+1;i<(m+1)/2;i++){
                I l=m-i,d2=(l-i)*(l-i);
                prod=sq[i]*a[i]*a[l];
                accum(s,prod,-d2*(d2-2*m+1-h*h));
                accum(v,prod,4*d2-2*m);
            }
            if(m%2==0 && m/2>h){
                I i=m/2;
                prod=a[i]*a[i]*sq[i]; accum(v,prod,-m);
            }
            divexact(s,m*m*((m-1)*(m-1)-h*h)); a[m]=s;
            accum(v,s,4*m*m-2*m); previous[h]=v;
        }
        if(!at.count(m) && m!=8) continue;
        std::vector<Z> w(m+1);
        mpz_fac_ui(w[0].get_mpz_t(),m);
        for(I i=1;i<=m;i++){
            w[i]=w[i-1]*(m+1-i); divexact(w[i],i*i);
        }
        std::map<I,Z> cache;
        auto cdf=[&](I h)->const Z& {
            if(cache.count(h)) return cache.at(h);
            Z u=w[0];
            for(I i=h+1;i<=m;i++)
                mpz_addmul(u.get_mpz_t(),w[i].get_mpz_t(),g[h][i].get_mpz_t());
            if(u<=0 || u>w[0]) std::abort();
            return cache.emplace(h,std::move(u)).first->second;
        };
        if(m==8){
            I sum=0,h=0;
            for(I p:{1,1429,14337,17557,6105,841,49,1}){
                sum+=p; if(cdf(++h)!=sum) std::abort();
            }
            std::cout<<"Gessel check: paper's complete n=8 row agrees"<<std::endl;
            continue;
        }
        for(auto [b,k,sur]:at[m]){
            auto &r=stats[b];
            I lo=k-J-1,ini=-1,dep=-1,stop=-1;
            std::vector<Z> row;
            for(I h=lo;h<=k+J+1;h++){
                Z p=cdf(h)-cdf(h-1);
                if(p<=0) std::abort();
                row.push_back(std::move(p));
            }
            for(I j=0;j<=J;j++){
                I i=k-lo;
                Z A=row[i]*row[i],B=row[i-1]*row[i+1];
                if(B<=0) std::abort();
                I q=Z(1000000*A/B).get_si();
                if(!j) ini=q;
                if(q>=2618034 || (q==2618033 && (2*A-3*B)*(2*A-3*B)>=5*B*B)){
                    dep=j;stop=q;break;
                }
                std::vector<Z> next;
                for(I l=1;l+1<(I)row.size();l++){
                    Z x=row[l]*row[l],y=row[l-1]*row[l+1];
                    if(x<y){
                        std::cout<<"ACTUAL NEGATIVE n k depth floor(1e6*parent_rho) "
                                 <<m<<" "<<lo+l<<" "<<j+1<<" "<<Z(1000000*x/y)<<std::endl;
                        return 0;
                    }
                    next.emplace_back(x-y);
                }
                row.swap(next);++lo;
            }
            if((m==420 && k==35 && !(dep==2 && stop==2767081)) ||
               (m==768 && k==48 && !(dep==3 && stop==5700087)) ||
               (m==1536 && k==64 && !(dep==2 && stop==3160218))) std::abort();
            if(dep<0) r.miss++; else r.hist[dep]++;
            if(!r.count || ini<r.min0){r.min0=ini;r.minN=m;r.minK=k;}
            if(sur>r.maxSur){
                r.maxSur=sur;r.maxN=m;r.maxK=k;r.actual0=ini;r.lastJ=dep;r.lastQ=stop;
            }
            r.count++;
            if(m==lastN[b]){
                std::cout<<"b "<<b<<" resolved "<<r.count<<" first_R_hist";
                for(I x:r.hist) std::cout<<" "<<x;
                std::cout<<" misses "<<r.miss<<" weakest_actual_(n,k,micro_rho0) "
                         <<r.minN<<" "<<r.minK<<" "<<r.min0
                         <<" closest_surrogate_to_one_(n,k,sur,actual,j,stop) "
                         <<r.maxN<<" "<<r.maxK<<" "<<r.maxSur<<" "<<r.actual0<<" "
                         <<r.lastJ<<" "<<r.lastQ<<std::endl;
            }
        }
    }
}
"""
with TemporaryDirectory() as d:
    p, exe = Path(d)/"resolve.cc", Path(d)/"resolve"
    p.write_text(src)
    build = run(["c++","-std=c++17","-O2",str(p),"-lgmpxx","-lgmp","-o",str(exe)],
                stderr=PIPE,text=True)
    if build.returncode:
        print(build.stderr[:1500])
    else:
        try:
            result = run([str(exe)], timeout=279)
            if result.returncode:
                print("exit",result.returncode)
        except TimeoutExpired:
            print("Time limit; only printed ray summaries are complete.")
```
