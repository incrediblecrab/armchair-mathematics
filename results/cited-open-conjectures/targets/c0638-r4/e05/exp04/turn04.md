```python
from pathlib import Path
from subprocess import run, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic

# Stream the dilogarithm coefficients along k=r-i instead of constructing
# the whole finite-difference triangle. All divisions in that update are exact.
src = r'''
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cstdlib>
using Z=mpz_class;
using V=std::vector<Z>;
Z ex(Z x,unsigned long d) {
    if(!mpz_divisible_ui_p(x.get_mpz_t(),d)) std::abort();
    mpz_divexact_ui(x.get_mpz_t(),x.get_mpz_t(),d); return x;
}
Z floorq(const Z& a,const Z& b) {
    Z q; mpz_fdiv_q(q.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t()); return q;
}
void bessel(long i,long n,V& g,V& mu,V& a) {
    for(long s=0;s<i;s++) g[s]=mu[s]=a[s]=0;
    Z h1=0,h2=0;
    for(long s=i;s<=n;s++){
        long ss=s*s;
        Z b1=-ss*g[s-1], b2=s*b1-ss*h1, b3=s*b2-ss*h2;
        if(s==i) g[s]=1;
        else g[s]=ex(i*i*b1-b3-ss*(4*h1+2*g[s-1]),s*(ss-i*i));
        h1=s*g[s]+b1; h2=ss*g[s]+b2;
        mu[s]=ex(h1+i*g[s],2);
        a[s]=ex(mu[s]+ss*a[s-1],s);
    }
}
int main(int argc,char**argv){
    long m=std::atol(argv[1]), v=m*m*m, n=v*v+1,lo=2*v-3*m,hi=2*v+m*m;
    long cap=n-2*lo+1;
    Z den=1,scale("1000000000000000000000000");
    for(long k=2;k<=cap;k++) mpz_lcm_ui(den.get_mpz_t(),den.get_mpz_t(),k);
    den*=den;
    V g(n+1),prev(n+1),mu(n+1),occ(n+1),choose(n+1),A(hi+2),B(hi+1);
    Z bin=1;
    for(long r=0;r<=n;r++){
        choose[r]=bin*bin;
        if(r<n) bin=ex(bin*(n-r),r+1);
    }
    bessel(lo-1,n,prev,mu,occ); A[lo-1]=occ[n];
    for(long i=lo;i<=hi+1;i++){
        bessel(i,n,g,mu,occ); A[i]=occ[n];
        if(i>lo){
            long j=i-1;
            Z L=A[j]-B[j]; if(L<0) L=0;
            Z G=L*L-A[j-1]*A[j+1];
            std::cout<<n<<" "<<j<<" "<<floorq(scale*G,A[j]*A[j])
                     <<" "<<floorq(scale*B[j],A[j])<<std::endl;
        }
        if(i>hi) break;
        Z diag=0,corr=0,tr=0,W=0,X=den,Y=0;
        for(long r=i;r<=n-i;r++){
            long s=n-r,k=r-i,M=2*r;
            // W=den [x^k](1-x)^(M-1) Li_2(x).
            // X,Y are den [x^k](1-x)^M times 1,-log(1-x), respectively
            // (the log multiplies the generating series before extraction).
            Z xp=ex(-(M-k)*X,k+1), xm=ex(-k*X,M-k+1);
            Z yp=ex(X-(M-k)*Y,k+1), ym=ex(xm-k*Y,M-k+1);
            Z wm=ex(Y-k*W,M-k), wp=ex(yp-(M-1-k)*W,k+1);
            Z ek=W-wm, en=wp-W;
            if(r==i+1) tr=1;
            else if(r>i+1) tr=ex(-tr*((2*r-2)*(2*r-3)),(r-i-1)*(r+i-1));
            diag+=choose[r]*(occ[s]*tr);
            corr+=choose[r]*(2*r*(mu[s]*W)-s*s*(g[s-1]*en+prev[s-1]*ek));
            W=en-ek; X=xp-2*X+xm; Y=yp-2*Y+ym;
        }
        if(!mpz_divisible_p(corr.get_mpz_t(),den.get_mpz_t())) std::abort();
        mpz_divexact(corr.get_mpz_t(),corr.get_mpz_t(),den.get_mpz_t());
        B[i]=diag+corr;
        if(B[i]<0) std::abort();
        prev.swap(g);
    }
}
'''
start=monotonic()
with TemporaryDirectory() as td:
    path=Path(td)/"scan.cpp"
    exe=Path(td)/"scan"
    path.write_text(src)
    run(["c++","-O3","-std=c++17",str(path),"-o",str(exe),"-lgmpxx","-lgmp"],check=True)
    check=run([str(exe),"3"],capture_output=True,text=True,check=True)
    rows=[tuple(map(int,line.split())) for line in check.stdout.splitlines()]
    assert len(rows)==19 and rows[3][2]==-146188189912945179026674
    assert rows[-1][2:]==(54619541895458217915593,55174777480509)
    print("n j floor(10^24 G/A^2) floor(10^24 B/A)",flush=True)
    for m in (4,5):
        try:
            run([str(exe),str(m)],check=True,timeout=max(1,285-(monotonic()-start)))
            print("finished m =",m,"elapsed",round(monotonic()-start,1),flush=True)
        except TimeoutExpired:
            print("time budget reached during m =",m,flush=True)
            break
```
