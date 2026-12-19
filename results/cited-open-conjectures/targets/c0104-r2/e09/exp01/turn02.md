```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="sgs_two_holes_"))
print("work:", work, flush=True)
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z = mpz_class;
using namespace std;
using Clock = chrono::steady_clock;
double elapsed(Clock::time_point t) { return chrono::duration<double>(Clock::now()-t).count(); }
Z power(const Z& x, unsigned n) { Z z; mpz_pow_ui(z.get_mpz_t(),x.get_mpz_t(),n); return z; }
void subprod(Z& x,const Z& a,const Z& b) { mpz_submul(x.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t()); }
void divide(Z& z,const Z& a) { if(a==0) throw runtime_error("zero divisor"); mpz_divexact(z.get_mpz_t(),z.get_mpz_t(),a.get_mpz_t()); }
struct Hole {
    int h,k,D,w,U,g;
    FILE* f;
};
vector<Z> minors(int r,int s,int x,const Z& B) {
    vector<Z> p(2*r+s+1); p[0]=1;
    for(int n=1;n<=2*r+s;++n) {
        p[n]=x;
        for(int j=1;j<n;++j) p[n]*=(B*j+(x+n-j));
    }
    vector<vector<Z>> A(r,vector<Z>(r+2));
    for(int i=0;i<r;++i) for(int j=0;j<r+2;++j) A[i][j]=p[s+i+j];
    Z prev=1,z;
    for(int k=0;k<r-1;++k) {
        for(int i=k+1;i<r;++i) for(int j=k+1;j<r+2;++j) {
            z=A[k][k]*A[i][j]; subprod(z,A[i][k],A[k][j]);
            if(k) divide(z,prev);
            A[i][j].swap(z);
        }
        prev=A[k][k];
    }
    const Z& det=A[r-1][r-1];
    vector<array<Z,2>> U(r);
    for(int i=r-1;i>=0;--i) for(int e=0;e<2;++e) {
        z=det*A[i][r+e];
        for(int j=i+1;j<r;++j) subprod(z,A[i][j],U[j][e]);
        divide(z,A[i][i]); U[i][e].swap(z);
    }
    vector<Z> out;
    for(int h=0;h<r+1;++h) for(int k=h+1;k<r+2;++k) {
        if(h==r) z=det;
        else if(k>=r) { z=U[h][r+1-k]; if((r-1-h)%2) z=-z; }
        else {
            z=U[h][0]*U[k][1]; subprod(z,U[h][1],U[k][0]);
            divide(z,det); if((h+k+1)%2) z=-z;
        }
        out.push_back(z);
    }
    return out;
}
vector<Z> interpolate(vector<Z> v) {
    int g=int(v.size())-1; vector<Z> a(g+1),c(g+1); Z fac=1;
    for(int k=0;k<=g;++k) {
        if(k) fac*=k;
        if(!mpz_divisible_p(v[0].get_mpz_t(),fac.get_mpz_t())) throw runtime_error("nonintegral Newton coefficient");
        a[k]=v[0]; divide(a[k],fac);
        for(int j=0;j<g-k;++j) v[j]=v[j+1]-v[j];
    }
    c[0]=a[g];
    for(int k=g-1;k>=0;--k) {
        for(int j=g-k;j>=1;--j) c[j]=c[j-1]-(k+1)*c[j];
        c[0]=a[k]-(k+1)*c[0];
    }
    return c;
}
void run(int r,int s,bool probe) {
    auto start=Clock::now();
    int d=r*(r-1)/2,L=2*d+2*r+r*s,nmax=2*r+s;
    Z M=(L+1)*power(Z(L+1+nmax),nmax-1),fac;
    mpz_fac_ui(fac.get_mpz_t(),r);
    Z bound=2*fac*power(M,r);
    unsigned bits=8*((mpz_sizeinbase(bound.get_mpz_t(),2)+7)/8);
    Z B=Z(1)<<bits;
    if(probe) {
        auto z=minors(r,s,L+1,B);
        cout<<"PROBE "<<r<<" "<<s<<" seconds/point "<<elapsed(start)
            <<" holes "<<z.size()<<" bits/digit "<<bits<<endl; return;
    }
    vector<Hole> holes;
    for(int h=0;h<=r;++h) for(int k=h+1;k<=r+1;++k) {
        int D=d+r*s+(r+1)*(r+2)/2-h-k, w=r-(s==0 && h!=0);
        FILE* f=tmpfile(); if(!f) throw runtime_error("tmpfile");
        holes.push_back({h,k,D,w,(D-w)/2,D-w-9,f});
    }
    Z roundlo=Z(1)<<(9*bits-1);
    for(int x=1;x<=L+1;++x) {
        auto z=minors(r,s,x,B);
        for(size_t j=0;j<holes.size();++j) {
            const auto& H=holes[j];
            if(x>H.g+2) continue;
            Z q=z[j],den=power(Z(x),H.w);
            if(!mpz_divisible_p(q.get_mpz_t(),den.get_mpz_t())) throw runtime_error("x factor");
            divide(q,den);
            // Recover the packed polynomial consisting only of a-degrees 9,...,U.
            q+=roundlo;
            mpz_fdiv_q_2exp(q.get_mpz_t(),q.get_mpz_t(),9*bits);
            unsigned K=(H.U-8)*bits;
            mpz_fdiv_r_2exp(q.get_mpz_t(),q.get_mpz_t(),K);
            if(mpz_tstbit(q.get_mpz_t(),K-1)) q-=(Z(1)<<K);
            if(!mpz_out_raw(H.f,q.get_mpz_t())) throw runtime_error("scratch write");
        }
    }
    cout<<"EVALUATED "<<r<<" "<<s<<" seconds "<<elapsed(start)<<endl;
    long pos=0,zero=0,neg=0,unexpected=0;
    Z smallest=0,sample=0; array<int,5> arg{};
    for(auto& H:holes) {
        rewind(H.f);
        vector<Z> vals(H.g+1); Z spare;
        for(auto& y:vals) if(!mpz_inp_raw(y.get_mpz_t(),H.f)) throw runtime_error("scratch read");
        if(!mpz_inp_raw(spare.get_mpz_t(),H.f)) throw runtime_error("spare read");
        fclose(H.f);
        auto c=interpolate(move(vals));
        Z check=0;
        for(int j=H.g;j>=0;--j) check=check*(H.g+2)+c[j];
        if(check!=spare) throw runtime_error("spare point mismatch");
        for(int t=0;t<=H.D-d-7;++t) {
            int m=H.D-t;
            if(t<H.w) { zero+=max(0,m-17); continue; }
            Z q=c.at(t-H.w);
            // divmod with centered radix digits, reading low a-degree first.
            for(int u=9;u<=m/2;++u) {
                int v=m-u, mult=1+(u!=v);
                Z digit;
                mpz_fdiv_r_2exp(digit.get_mpz_t(),q.get_mpz_t(),bits);
                mpz_fdiv_q_2exp(q.get_mpz_t(),q.get_mpz_t(),bits);
                if(mpz_tstbit(digit.get_mpz_t(),bits-1)) { digit-=B; ++q; }
                if(digit>0) {
                    pos+=mult;
                    if(smallest==0 || digit<smallest) { smallest=digit; arg={H.h,H.k,t,u,v}; }
                } else if(digit==0) { zero+=mult; unexpected+=mult; }
                else {
                    neg+=mult;
                    cout<<"NEGATIVE CANDIDATE r s h k t u v value "<<r<<" "<<s<<" "<<H.h<<" "<<H.k<<" "
                        <<t<<" "<<u<<" "<<v<<" "<<digit<<endl; return;
                }
                if(H.h==2 && H.k==r-1 && u==9 && m==d+7) sample=digit;
            }
        }
    }
    cout<<"RESULT "<<r<<" "<<s<<" minors "<<holes.size()<<" pos "<<pos<<" zero "<<zero<<" neg "<<neg
        <<" unexpected "<<unexpected<<" min "<<smallest<<" at";
    for(auto a:arg) cout<<" "<<a;
    cout<<" sample "<<sample<<" seconds "<<elapsed(start)<<endl;
}
int main(int argc,char** argv) {
    for(int i=1;i+1<argc;i+=2) {
        int r=atoi(argv[i]),s=atoi(argv[i+1]);
        run(abs(r),s,r<0);
    }
}
'''
(work/"search.cpp").write_text(src)
cmd = [shutil.which("g++") or "c++", "-O3", "-std=c++17",
       str(work/"search.cpp"), "-lgmpxx", "-lgmp", "-o", str(work/"search")]
subprocess.run(cmd, check=True)
subprocess.run([str(work/"search"), "8","0", "10","0", "10","1",
                "-16","1", "12","0", "12","1"], check=True)
```
