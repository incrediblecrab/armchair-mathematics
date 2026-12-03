```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

# Normalize the same Toda equation by exp(z). H_k = exp(-z)D_k - 1
# starts in degree k+1, so its quadratic terms start late. March both
# H_k and V_k = D_k-exp(z) in degree; only H needs a coefficient history.
source = r'''
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
using Z = mpz_class;
const int N = 1536;
const Z Q = Z(1) << 144;
Z cut;
void addmul(Z& a,const Z& b,const Z& c) {
    mpz_addmul(a.get_mpz_t(),b.get_mpz_t(),c.get_mpz_t());
}
void submul(Z& a,const Z& b,const Z& c) {
    mpz_submul(a.get_mpz_t(),b.get_mpz_t(),c.get_mpz_t());
}
struct Result { int depth, negk; vector<int> hist; };
Result direct(vector<Z> a) {
    int n = int(a.size())-2;
    vector<int> hist;
    for(int t=0;;t++) {
        vector<Z> b(n+2);
        bool ok=true;
        int mn=1000000000;
        for(int k=1;k<=n;k++)
            if(a[k]<0) return {t,k,hist};
        for(int k=1;k<=n;k++) {
            Z A=a[k]*a[k], B=a[k-1]*a[k+1];
            b[k]=A-B;
            if(B>0) {
                Z f=1000*A/B;
                if(f<mn) mn=f.get_si();
                Z d=2*A-3*B;
                if(d<0 || d*d<5*B*B) ok=false;
            }
        }
        hist.push_back(mn);
        if(ok) return {t,0,hist};
        swap(a,b);
    }
}
Result inspect(const vector<Z>& a) {
    int n=int(a.size())-2;
    vector<Z> l(n+2),h(n+2),ll(n+2),hh(n+2);
    for(int k=2;k<n;k++) {
        Z A=a[k]*a[k], B=Q*a[k-1]*a[k+1], rem;
        mpz_fdiv_qr(l[k].get_mpz_t(),rem.get_mpz_t(),B.get_mpz_t(),A.get_mpz_t());
        h[k]=l[k]+int(rem!=0);
    }
    vector<int> hist;
    for(int t=0;;t++) {
        Z L=*max_element(l.begin(),l.end()), R=*max_element(h.begin(),h.end());
        if(L==0 || R>=Q || (L<=cut && R>cut)) return direct(a);
        Z lb=1000*Q/R, ub=1000*Q/L;
        if(lb!=ub) return direct(a);
        hist.push_back(lb.get_si());
        if(R<=cut) return {t,0,hist};
        for(int k=2;k<n;k++) {
            Z s=Q-l[k], num=l[k]*l[k]*(Q-h[k-1])*(Q-h[k+1]), den=Q*s*s;
            mpz_fdiv_q(ll[k].get_mpz_t(),num.get_mpz_t(),den.get_mpz_t());
            s=Q-h[k]; num=h[k]*h[k]*(Q-l[k-1])*(Q-l[k+1]); den=Q*s*s;
            mpz_cdiv_q(hh[k].get_mpz_t(),num.get_mpz_t(),den.get_mpz_t());
        }
        swap(l,ll); swap(h,hh);
    }
}
int main() {
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    Z root=5*Q*Q;
    mpz_sqrt(root.get_mpz_t(),root.get_mpz_t());
    cut=(3*Q-root-1)/2;
    vector<vector<Z>> H(N/2+3),S(N/2+2);
    for(int k=0;k<int(H.size());k++) H[k].resize(k+1);
    vector<Z> h(N+3),hn(N+3),v0(N+3),v(N+3),vn(N+3);
    Z fac=1;
    map<int,pair<int,int>> control={{60,{4,4832}},{97,{4,2638}},
      {194,{5,2627}},{256,{6,4317}},{388,{6,2621}},{512,{7,4305}},
      {640,{7,3213}},{690,{7,2952}}};
    int begin=0,last=0,depth=-1,mn=0,arg=0;
    for(int m=0;m<N;m++) {
        int n=m+1;
        vector<Z> C(m+1),W(m/2+1),E(m+1);
        Z c=1,prev=0;
        for(int i=0;i<=m;i++) {
            C[i]=c*c;
            if(i<=m/2) { Z d=c-prev; W[i]=d*d; }
            prev=c; c=c*(m-i)/(i+1);
        }
        E[m]=1;
        for(int i=m;i>0;i--) E[i-1]=E[i]*(i*i)/(m-i+1);
        fac*=n;
        hn[0]=(n%2 ? -fac : fac); vn[0]=-fac;
        H[0].push_back(hn[0]);
        for(int k=1;k<=m;k++) {
            hn[k]=h[k-1]+h[k+1]-2*h[k];
            vn[k]=(2*m-1)*v[k]+v[k-1]+v[k+1]-(m*m)*v0[k];
            int first=2*k+2;
            if(first<=m) {
                // S = H_{k-1}H_{k+1} - H_k^2
                //     - H_k(H'_k+zH''_k) + z(H'_k)^2.
                Z s=0,p;
                for(int i=k;i<=m-k-2;i++){
                    p=C[i]*H[k-1][i]; addmul(s,p,H[k+1][m-i]);
                }
                for(int i=k+1;i<=m/2;i++) {
                    p=C[i]*H[k][i];
                    if(i!=m-i) p*=2;
                    submul(s,p,H[k][m-i]);
                    p=W[i]*H[k][i]; submul(s,p,H[k][m+1-i]);
                }
                hn[k]+=s;
                S[k].push_back(std::move(s));
                for(int i=first;i<=m;i++) addmul(vn[k],E[i],S[k][i-first]);
            }
            if(k<int(H.size()) && n<=N-k+2) H[k].push_back(hn[k]);
        }
        h.swap(hn); v0.swap(v); v.swap(vn);
        if(n==10 || control.count(n) || n>=691) {
            vector<Z> a(n+2);
            Z total=0;
            for(int k=1;k<=n;k++) {
                a[k]=v[k]-v[k-1]; assert(a[k]>0); total+=a[k];
            }
            Z cat;
            mpz_bin_uiui(cat.get_mpz_t(),2*n,n);
            assert(total==fac && a[1]==1 && a[2]==cat/(n+1)-1);
            assert(a[n]==1 && a[n-1]==(n-1)*(n-1));
            if(n==10) {
                vector<Z> ref={0,1,16795,569794,1604098,1100902,296326,38281,2521,81,1,0};
                assert(a==ref);
            } else {
                Result r=inspect(a);
                if(r.negk) {
                    cout<<"NEGATIVE n,k,t "<<n<<" "<<r.negk<<" "<<r.depth<<"\nBase window:";
                    for(int j=r.negk-r.depth;j<=r.negk+r.depth;j++)
                        cout<<" "<<(j>=1 && j<=n ? a[j] : Z(0));
                    cout<<endl; return 0;
                }
                int score=r.hist.back();
                if(control.count(n)) {
                    assert(r.depth==control[n].first && score==control[n].second);
                } else {
                    if(depth!=r.depth) {
                        if(begin) cout<<"Certified run "<<begin<<".."<<last<<" depth "<<depth
                                      <<" minimum floor(1000*ratio) "<<mn<<" at n="<<arg<<endl;
                        begin=n; depth=r.depth; mn=score; arg=n;
                    }
                    if(score<mn) {mn=score;arg=n;}
                    last=n;
                }
                if(n==690 || n==691 || n%128==0) {
                    cout<<"n "<<n<<" depth "<<r.depth<<" floors from depth 4:";
                    for(int j=4;j<=r.depth;j++) cout<<" "<<r.hist[j];
                    cout<<" seconds "<<int(sec())<<endl;
                }
            }
        }
        if(sec()>263) break;
    }
    if(begin) cout<<"Certified run "<<begin<<".."<<last<<" depth "<<depth
                  <<" minimum floor(1000*ratio) "<<mn<<" at n="<<arg<<endl;
    cout<<"Finished in "<<int(sec())<<" seconds"<<endl;
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("C++ compiler unavailable")
else:
    with tempfile.TemporaryDirectory() as td:
        src = Path(td, "search.cpp")
        exe = Path(td, "search")
        src.write_text(source)
        build = subprocess.run([compiler, "-O2", "-std=c++17", str(src), "-lgmpxx",
                                "-lgmp", "-o", str(exe)], capture_output=True, text=True)
        if build.returncode:
            print("GMP build unavailable:", build.stderr[:1500])
        else:
            p = subprocess.run([str(exe)], timeout=285)
            print("Search exit:", p.returncode)
```
