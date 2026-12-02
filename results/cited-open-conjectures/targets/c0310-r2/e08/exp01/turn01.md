```python
import pathlib
import subprocess
import tempfile

# Exact radix-2 interpolation in Z/(2^8192+1). This single modulus is
# larger than twice the signed reconstruction bound for both ranks.
src = r"""
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using Z = mpz_class;
using V = std::vector<Z>;
constexpr int W = 8192;
const Z M = (Z(1)<<W)+1, HALF=M/2;

void check(bool b, const char* msg) { if (!b) throw std::runtime_error(msg); }
void reduce(Z& x) {
    static Z hi;
    mpz_fdiv_q_2exp(hi.get_mpz_t(),x.get_mpz_t(),W);
    mpz_fdiv_r_2exp(x.get_mpz_t(),x.get_mpz_t(),W);
    x-=hi;
    while(x<0) x+=M;
    while(x>=M) x-=M;
}
void shift(Z& z,const Z& x,int e) {
    static Z hi;
    e=(unsigned)e%(2*W);
    int s=e%W;
    if(s) {
        mpz_fdiv_q_2exp(hi.get_mpz_t(),x.get_mpz_t(),W-s);
        mpz_fdiv_r_2exp(z.get_mpz_t(),x.get_mpz_t(),W-s);
        mpz_mul_2exp(z.get_mpz_t(),z.get_mpz_t(),s);
        z-=hi;
    } else z=x;
    if(e>=W) z=-z;
    if(z<0) z+=M;
}
Z power(unsigned b,unsigned e) {
    Z z; mpz_ui_pow_ui(z.get_mpz_t(),b,e); return z;
}
struct Core { V p,q; Z d=1; };

// The monic orthogonal polynomials p_r,p_{r+1} give the last two
// inverse columns up to triangular change of basis. Jacobi's identity
// therefore uses det(H_r) times their 2-by-2 coefficient minors.
bool core(int r,int e,Core& out) {
    int m=2*r+2;
    V s(m+1),prev(m+1),next(m+1),p(r+2),q(r+2),v(r+2);
    Z temp,inv,oldinv=0,ratio,oldratio=0,alpha,beta;
    for(int n=0;n<=m;n++) {
        s[n]=1;
        for(int h=1;h<=n;h++) {
            shift(temp,s[n],e);
            s[n]=h*s[n]+(n+1-h)*temp;
            reduce(s[n]);
        }
    }
    out.d=1; p[0]=1;
    for(int k=0;k<=r;k++) {
        if(!mpz_invert(inv.get_mpz_t(),s[k].get_mpz_t(),M.get_mpz_t())) return false;
        if(k<r) { out.d*=s[k]; reduce(out.d); }
        else out.p=p;
        ratio=s[k+1]*inv; reduce(ratio);
        alpha=ratio-oldratio; if(alpha<0) alpha+=M;
        beta=s[k]*oldinv; reduce(beta);
        for(int j=0;j<=k+1;j++) {
            v[j]=-alpha*p[j]-beta*q[j];
            if(j) v[j]+=p[j-1];
            reduce(v[j]);
        }
        for(int j=k+1;j<=m-k-1;j++) {
            next[j]=s[j+1]-alpha*s[j]-beta*prev[j];
            reduce(next[j]);
        }
        prev.swap(s); s.swap(next); q.swap(p); p.swap(v);
        oldinv=inv; oldratio=ratio;
    }
    if(!mpz_invert(inv.get_mpz_t(),s[r+1].get_mpz_t(),M.get_mpz_t())) return false;
    out.q.swap(p); return true;
}

void interpolate(V& a,int offset,const std::vector<int>& rev,int lg) {
    int L=a.size(); Z t;
    for(int i=0;i<L;i++) if(i<rev[i]) a[i].swap(a[rev[i]]);
    for(int len=2;len<=L;len*=2)
        for(int j=0;j<len/2;j++)
            for(int i=j;i<L;i+=len) {
                Z &x=a[i], &y=a[i+len/2];
                shift(t,y,-j*(2*W/len));
                y=x-t; if(y<0) y+=M;
                x+=t; if(x>=M) x-=M;
            }
    for(int k=0;k<L;k++) shift(a[k],a[k],-lg-offset*k);
}

// Independent integer Bareiss determinant at (a,b)=(1,1).
Z at_one(int r,int u,int v) {
    std::vector<V> A(r,V(r));
    for(int i=0;i<r;i++)
        for(int j=0,k=0;j<=r+1;j++) if(j!=u && j!=v)
            A[i][k++]=power(i+j+1,i+j);
    Z d=1;
    for(int k=0;k<r-1;k++) {
        for(int i=k+1;i<r;i++) for(int j=k+1;j<r;j++) {
            Z z=A[k][k]*A[i][j]-A[i][k]*A[k][j];
            check(mpz_divisible_p(z.get_mpz_t(),d.get_mpz_t()),"Bareiss division");
            mpz_divexact(A[i][j].get_mpz_t(),z.get_mpz_t(),d.get_mpz_t());
        }
        d=A[k][k];
    }
    return A.back().back();
}

void run(int r) {
    int Dmax=r*(r+1),L=1,lg=0;
    while(L<=Dmax) { L*=2; lg++; }
    Z fac; mpz_fac_ui(fac.get_mpz_t(),r);
    Z bound=fac*power(2*r+1,Dmax);
    check(2*bound<M,"insufficient modulus");
    int stride=2*W/L,offset=0,skipped=0;
    std::vector<Core> C(L);
    std::vector<int> nodes,partner(L),rev(L);
    bool ok=false;
    for(int trial=0;trial<stride && !ok;trial++) {
        offset=(stride/2+trial)%stride;
        nodes.clear(); ok=true;
        for(int j=0;j<L;j++) {
            partner[j]=(2*offset%stride==0)
                ? (2*L-j-2*offset/stride)%L : j;
            if(partner[j]<j) continue;
            if(!core(r,offset+stride*j,C[j])) { ok=false; skipped++; break; }
            nodes.push_back(j);
        }
    }
    check(ok,"no invertible evaluation grid");
    for(int i=1;i<L;i++) rev[i]=(rev[i/2]/2)+(i%2)*(L/2);
    V facts(r+2); facts[0]=1;
    for(int i=1;i<=r+1;i++) facts[i]=facts[i-1]*i;
    long halves=0,full=0,zeros=0,nonincreasing=0;
    int minors=0;
    V a(L);
    for(int u=0;u<=r;u++) for(int v=u+1;v<=r+1;v++) {
        int D=r*r+r+1-u-v;
        for(int j:nodes) {
            const Core& c=C[j];
            Z& z=a[j];
            z=c.p[u]*c.q[v]-c.p[v]*c.q[u]; reduce(z);
            z*=c.d;
            if((1+u+v)%2) z=-z;
            reduce(z);
            if(partner[j]!=j) shift(a[partner[j]],z,-(offset+stride*j)*D);
        }
        interpolate(a,offset,rev,lg);
        Z c0=1;
        for(int j=0;j<=r+1;j++) if(j!=u && j!=v) {
            c0*=facts[j];
            for(int i=0;i<j;i++) if(i!=u && i!=v) c0*=j-i;
        }
        check(a[0]==c0,"factorial Vandermonde endpoint");
        for(int k=D+1;k<L;k++) check(a[k]==0,"degree overflow");
        for(int k=0;k<=D/2;k++) {
            check(a[k]==a[D-k],"reflection");
            Z z=a[k]; if(z>HALF) z-=M;
            check(abs(z)<=bound,"signed reconstruction bound");
            if(z<0) {
                std::cout<<"NEGATIVE r="<<r<<" omitted="<<u<<","<<v
                         <<" D="<<D<<" k="<<k<<" coefficient="<<z<<std::endl;
                return;
            }
            zeros+=(z==0);
            if(k && z<=a[k-1]) nonincreasing++;
        }
        if(u==1 && v==r-1) {
            Z total=std::accumulate(a.begin(),a.begin()+D+1,Z(0));
            check(total==at_one(r,u,v),"independent determinant at (1,1)");
            std::cout<<"sample r="<<r<<" omitted="<<u<<","<<v<<" D="<<D
                     <<" midpoint_bits="<<mpz_sizeinbase(a[D/2].get_mpz_t(),2)
                     <<" midpoint_mod_1000000007="<<a[D/2]%1000000007
                     <<std::endl;
        }
        minors++; halves+=D/2+1; full+=D+1;
    }
    std::cout<<"DONE r="<<r<<" minors="<<minors<<" degrees="<<r*(r-1)<<".."<<Dmax
             <<" through_midpoint="<<halves<<" full="<<full<<" zeros_in_half="<<zeros
             <<" nonincreasing_steps_in_half="<<nonincreasing
             <<" skipped_grids="<<skipped<<" offset="<<offset
             <<" bound_bits="<<mpz_sizeinbase(bound.get_mpz_t(),2)<<std::endl;
}
int main() { run(27); run(35); }
"""
with tempfile.TemporaryDirectory() as td:
    path = pathlib.Path(td)
    (path / "scan.cpp").write_text(src)
    subprocess.run(["c++", "-std=c++17", "-O3", str(path / "scan.cpp"),
                    "-lgmpxx", "-lgmp", "-o", str(path / "scan")], check=True)
    subprocess.run([str(path / "scan")], check=True)
```
