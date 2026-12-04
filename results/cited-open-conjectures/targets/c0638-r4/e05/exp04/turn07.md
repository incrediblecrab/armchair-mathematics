```python
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

# Finish the m=5 band. K_ii-K_(i+1,i+1)=J_i^2 lets us update the
# one-site series by subtraction. All coefficient arrays use (s!)^2 scaling.
src = r'''
#include <gmpxx.h>
#include <cstdlib>
#include <iostream>
#include <vector>
using Z=mpz_class;
using V=std::vector<Z>;

Z exact(Z x,unsigned long d){
    if(!mpz_divisible_ui_p(x.get_mpz_t(),d)) std::abort();
    mpz_divexact_ui(x.get_mpz_t(),x.get_mpz_t(),d);
    return x;
}
Z floorq(const Z& x,const Z& d){
    Z q; mpz_fdiv_q(q.get_mpz_t(),x.get_mpz_t(),d.get_mpz_t()); return q;
}
void seed(long i,long N,V& g,V* occ){
    Z h1=0,h2=0;
    for(long s=i;s<=N;s++){
        long ss=s*s;
        Z b1=-ss*g[s-1], b2=s*b1-ss*h1, b3=s*b2-ss*h2;
        if(s==i) g[s]=1;
        else g[s]=exact(i*i*b1-b3-ss*(4*h1+2*g[s-1]),s*(ss-i*i));
        h1=s*g[s]+b1; h2=ss*g[s]+b2;
        if(occ) (*occ)[s]=exact(exact(h1+i*g[s],2)+ss*(*occ)[s-1],s);
    }
}
int main(int argc,char**argv){
    const long n=std::atol(argv[1]), lo=std::atol(argv[2]), hi=std::atol(argv[3]);
    const long cap=n-2*lo+1, N=n+hi-lo+1;
    Z den=1,scale("1000000000000000000000000");
    for(long k=2;k<=cap;k++) mpz_lcm_ui(den.get_mpz_t(),den.get_mpz_t(),k);
    den*=den;
    V g(N+1),prev(N+1),occ(N+1),choose(n+1);
    Z bin=1;
    for(long r=0;r<=n;r++){
        choose[r]=bin*bin;
        if(r<n) bin=exact(bin*(n-r),r+1);
    }
    seed(lo-1,N,prev,nullptr); seed(lo,N,g,&occ);
    Z Aprev=occ[n]+prev[n];
    for(long i=lo;i<=hi;i++){
        Z A=occ[n],Anext=A-g[n],diag=0,corr=0,tr=0,W=0,X=den,Y=0;
        for(long r=i;r<=n-i;r++){
            const long s=n-r,k=r-i,M=2*r;
            Z xp=exact(-(M-k)*X,k+1), xm=exact(-k*X,M-k+1);
            Z yp=exact(X-(M-k)*Y,k+1), ym=exact(xm-k*Y,M-k+1);
            Z wm=exact(Y-k*W,M-k), wp=exact(yp-(M-1-k)*W,k+1);
            Z ek=W-wm, en=wp-W;
            if(r==i+1) tr=1;
            else if(r>i+1) tr=exact(-tr*((2*r-2)*(2*r-3)),(r-i-1)*(r+i-1));
            const long ss=s*s;
            Z twice_mu=(s+i)*g[s]-ss*g[s-1];
            diag+=choose[r]*(occ[s]*tr);
            corr+=choose[r]*(r*(twice_mu*W)-ss*(g[s-1]*en+prev[s-1]*ek));
            W=en-ek; X=xp-2*X+xm; Y=yp-2*Y+ym;
        }
        if(!mpz_divisible_p(corr.get_mpz_t(),den.get_mpz_t())) std::abort();
        mpz_divexact(corr.get_mpz_t(),corr.get_mpz_t(),den.get_mpz_t());
        Z B=diag+corr, L=A-B;
        if(A<=0 || B<0 || Anext<=0) std::abort();
        if(L<0) L=0;
        Z G=L*L-Aprev*Anext;
        std::cout<<n<<" "<<i<<" "<<floorq(scale*G,A*A)<<" "<<floorq(scale*B,A)<<std::endl;
        if(i==hi) break;
        // J_(i+1)^2 = J_(i-1)^2 - (i/t) theta(J_i^2).
        for(long s=i-1;s<N-(i-lo);s++){
            if(s<=n) occ[s]-=g[s];
            prev[s]+=i*g[s]-exact(i*g[s+1],s+1);
        }
        prev.swap(g); Aprev=A;
        if(occ[n]!=Anext) std::abort();
    }
}
'''
with TemporaryDirectory() as td:
    path,exe=Path(td)/"suffix.cpp",Path(td)/"suffix"
    path.write_text(src)
    run(["c++","-O3","-std=c++17",str(path),"-o",str(exe),"-lgmpxx","-lgmp"],check=True)
    ref=run([str(exe),"730","47","51"],capture_output=True,text=True,check=True)
    rows=[tuple(map(int,s.split())) for s in ref.stdout.splitlines()]
    assert [s[2] for s in rows]==[-539181889491818192469617,-146188189912945179026674,
                                  41612072042508809976202,101151286939053152555347,
                                  112024984060789951325978]
    print("n j floor(10^24 G/A^2) floor(10^24 B/A)",flush=True)
    run([str(exe),"15626","257","275"],check=True)
```
