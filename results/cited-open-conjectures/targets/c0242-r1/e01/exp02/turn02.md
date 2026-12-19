```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using W = unsigned __int128;

string dec(W x) {
    string s;
    do { s += char('0' + x%10); x /= 10; } while (x);
    reverse(s.begin(), s.end()); return s;
}
int vp(U x, int p) {
    if (p == 2) return __builtin_ctzll(x);
    int e=0;
    while (x%p == 0) { x/=p; ++e; }
    return e;
}
int digits(W x, int p) {
    if (p==2) return __builtin_popcountll(U(x)) + __builtin_popcountll(U(x>>64));
    int s=0;
    while (x) { s+=x%p; x/=p; }
    return s;
}
int tab[252][252];
int unit(W x, int p) {
    int u=1;
    while (x) {
        int r=x%p; x/=p;
        u=u*tab[p][r]%p;
        if ((x&1) && u) u=p-u;
    }
    return u;
}
int strip(U x, int p) {
    while (x%p==0) x/=p;
    return x%p;
}

int main() {
    constexpr int N=(1<<22)-1, M=15015;
    auto start=chrono::steady_clock::now();
    vector<int> spf(N+3);
    for (int p=2; p*p<=N+2; ++p)
        if (!spf[p]) for (int j=p*p; j<=N+2; j+=p) if (!spf[j]) spf[j]=p;
    vector<int> primes;
    for (int p=2; p<=251; ++p) if (!spf[p]) {
        primes.push_back(p);
        tab[p][0]=1;
        for (int i=1;i<p;++i) tab[p][i]=tab[p][i-1]*i%p;
    }
    vector<char> square(M);
    for (int i=0;i<M;++i) square[i*i%M]=1;
    vector<W> odd;
    U screened=0, admissible=0, left=0, vcuts[252]={}, ucuts[252]={};
    W maxn=0;
    U maxa=0,maxc=0;
    int last=0;
    for (int a=1; a<=N; a+=2) {
        U b=a+2, s=a+1, ss=s*s, ab=ss-1, base=3*ss+1;
        W K=W(2)*ss*ab;
        int w=vp(s,2);
        odd.clear(); odd.push_back(1);
        auto add=[&](int x,int mult) {
            while (x>1) {
                int p=spf[x] ? spf[x] : x, e=0;
                do { x/=p; ++e; } while (x%p==0);
                size_t old=odd.size(); W power=1;
                for (int j=0;j<mult*e;++j) {
                    power*=p;
                    for (size_t i=0;i<old;++i) {
                        W v=odd[i]*power; odd.push_back(v);
                    }
                }
            }
        };
        add(a,1); add(b,1); add(s>>w,2);
        int zmin=w==1 ? 2 : 3;
        screened+=odd.size()*(2*w-zmin+1);
        for (int z=zmin; z<=2*w; ++z) for (W d: odd) {
            W D=d<<z, cc=D+base;
            if (!square[cc%M]) continue;
            // Floating point supplies only an initial guess for exact isqrt.
            U c=U(sqrt(double(cc)));
            while (W(c)*c>cc) --c;
            while (W(c+1)*(c+1)<=cc) ++c;
            if (W(c)*c!=cc || c<=b || c%4!=unsigned(a)%4) continue;
            W n=ab+K/D;
            if (n<=8192 || n<c) continue;
            if (K%D || !(n&1) || W(b)*(n-a)*(cc-W(b)*b)
                 !=W(a)*(n+b)*(cc-W(a)*a)) {
                cerr<<"divisor invariant failed\n"; return 1;
            }
            ++admissible;
            if (n>maxn) { maxn=n; maxa=a; maxc=c; }
            W h=(n-a)/2, k=(n-c)/2;
            bool rejected=false;
            for (int p:primes) {
                int e=vp(c-b,p)+vp(c+b,p)+vp(c,p)
                      -vp(b-a,p)-vp(b+a,p)-vp(a,p);
                int diff=(p-1)*e+digits(k,p)+digits(n-k,p)
                            -digits(h,p)-digits(n-h,p);
                if (diff) { ++vcuts[p]; rejected=true; break; }
                if (p==2) continue;
                int lu=strip(c-b,p)*strip(c+b,p)%p*strip(c,p)%p;
                int ru=strip(b-a,p)*strip(b+a,p)%p*strip(a,p)%p;
                lu=lu*unit(h,p)%p*unit(n-h,p)%p;
                ru=ru*unit(k,p)%p*unit(n-k,p)%p;
                if (lu!=ru) { ++ucuts[p]; rejected=true; break; }
            }
            if (!rejected) {
                ++left;
                cout<<"SURVIVOR "<<a<<" "<<b<<" "<<c<<" "<<dec(n)<<endl;
            }
        }
        last=a;
        if ((a&32767)==32767) {
            double elapsed=chrono::duration<double>(chrono::steady_clock::now()-start).count();
            if (a==32767 || (a&(a+1))==0)
                cout<<"checkpoint "<<a<<" "<<screened<<" "<<admissible<<" "<<left<<endl;
            if (elapsed>=210) break;
        }
    }
    cout<<"complete_through "<<last<<" divisors "<<screened<<" admissible "<<admissible
        <<" survivors "<<left<<"\nmax_n_tuple "<<maxa<<" "<<maxa+2<<" "<<maxc<<" "<<dec(maxn)<<"\n";
    for (int p:primes) if (vcuts[p] || ucuts[p])
        cout<<"p "<<p<<" valuation "<<vcuts[p]<<" stripped_unit "<<ucuts[p]<<"\n";
}
"""
cc = next((shutil.which(x) for x in ("c++", "g++", "clang++") if shutil.which(x)), None)
if cc is None:
    print("No native compiler; use pure Python for the next range.")
else:
    with tempfile.TemporaryDirectory() as td:
        prog = Path(td)/"scan"
        build = subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(prog)],
                               input=src, text=True, capture_output=True, timeout=30)
        if build.returncode:
            print("Compiler diagnostic:", build.stderr[:3000])
        else:
            run = subprocess.run([str(prog)], text=True, capture_output=True, timeout=250)
            print(run.stdout, end="")
            if run.returncode:
                print("Exit", run.returncode, run.stderr[:2000])
```
