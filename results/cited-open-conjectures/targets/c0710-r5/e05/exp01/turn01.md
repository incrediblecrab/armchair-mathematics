```python
import os
import shutil
import subprocess
import tempfile
from math import gcd, isqrt
from pathlib import Path

source = r"""
#include <algorithm>
#include <cassert>
#include <chrono>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using i64 = long long;
using Fac = vector<pair<int,int>>;

int b(int m) {
    int r = 3*m - (m%2 ? 2 : 1);
    return (r*r-1)/24;
}

i64 inverse(i64 a, i64 n) {
    i64 r=a, s=n, x=1, y=0;
    while (s) {
        i64 k=r/s;
        i64 t=r-k*s; r=s; s=t;
        t=x-k*y; x=y; y=t;
    }
    assert(r==1);
    return (x%n+n)%n;
}

vector<int> unity(const Fac& f) {
    vector<int> roots{0};
    int M=1;
    for (auto [p,e] : f) {
        int P=1;
        for (int j=0;j<e;j++) P*=p;
        vector<int> local{1};
        if (P>2) local.push_back(P-1);
        if (p==2 && e>=3) {
            local.push_back(P/2+1);
            local.push_back(P/2-1);
        }
        i64 inv=inverse(M,P);
        vector<int> next;
        for (int r:roots) for (int s:local) {
            i64 k=((s-r)*inv%P+P)%P;
            next.push_back(r+M*k);
        }
        roots.swap(next);
        M*=P;
    }
    return roots;
}

int main(int argc, char** argv) {
    int lo=stoi(argv[1]), hi=stoi(argv[2]);
    vector<int> spf(hi+1);
    for (int p=2;p<=hi;p++) if (!spf[p]) {
        spf[p]=p;
        if (1LL*p*p<=hi)
            for (int j=p*p;j<=hi;j+=p) if (!spf[j]) spf[j]=p;
    }
    i64 eligible=0, gaps=0, reps=0, groups=0, residues=0, blocks=0, ties=0;
    i64 least=numeric_limits<i64>::max(), best_a=0;
    int best_q=0, best_m=0, max_rho=0, ratio_num=0, ratio_den=1;
    int last=lo-1;
    Fac f;
    vector<int> divs;
    vector<pair<int,int>> pairs;
    auto start=chrono::steady_clock::now();
    for (int q=lo;q<=hi;q++) {
        if (q%1000==0 && chrono::steady_clock::now()-start>chrono::seconds(215))
            break;
        f.clear();
        int n=q, rho=1;
        while (n>1) {
            int p=spf[n], e=0;
            do { n/=p; ++e; } while (n%p==0);
            f.emplace_back(p,e);
            rho *= p!=2 ? 2 : (e==1 ? 1 : (e==2 ? 2 : 4));
        }
        assert(3LL*rho*rho<2LL*q);
        max_rho=max(max_rho,rho);
        if (1LL*rho*rho*ratio_den>1LL*ratio_num*q) {
            ratio_num=rho*rho; ratio_den=q;
        }
        if (rho<5) { last=q; continue; }
        ++eligible;
        map<int,int> seeds;
        for (int g=1;g<=rho/2-1;g++) {
            ++gaps;
            int product=q*g;
            if (product%4==2) continue;
            divs.assign(1,1);
            auto add_prime = [&](int p,int e) {
                int len=divs.size(), power=1;
                for (int j=1;j<=e;j++) {
                    power*=p;
                    for (int k=0;k<len;k++) divs.push_back(divs[k]*power);
                }
            };
            int t=g;
            for (auto [p,e]:f) {
                while (t%p==0) { t/=p; ++e; }
                add_prime(p,e);
            }
            while (t>1) {
                int p=spf[t],e=0;
                do { t/=p; ++e; } while (t%p==0);
                add_prime(p,e);
            }
            pairs.clear();
            for (int u:divs) {
                if (1LL*u*u>product) continue;
                int v=product/u;
                if ((v-u)%2) continue;
                int x=(v-u)/2;
                if (gcd(x,q)!=1) continue;
                pairs.emplace_back(1LL*x*x%q,x);
            }
            reps+=pairs.size();
            sort(pairs.begin(),pairs.end());
            i64 limit=1LL*q*(b(rho)-1-g);
            int retained=-1;
            for (size_t j=1;j<pairs.size();j++) {
                auto [r,x]=pairs[j];
                auto [s,z]=pairs[j-1];
                if (r!=s || r==retained) continue;
                assert(z<x);
                if (1LL*(x-z)*(x+z)<=limit) {
                    ++groups;
                    seeds.emplace(r,x%q);
                    retained=r;
                }
            }
        }
        residues+=seeds.size();
        if (!seeds.empty()) {
            auto U=unity(f);
            assert(int(U.size())==rho);
            for (auto [r,x]:seeds) {
                vector<int> R;
                for (int u:U) R.push_back(1LL*u*x%q);
                sort(R.begin(),R.end());
                assert(adjacent_find(R.begin(),R.end())==R.end());
                for (int i=0;i<rho;i++) {
                    assert(1LL*R[i]*R[i]%q==r);
                    R.push_back(R[i]+q);
                }
                for (int i=0;i<rho;i++) for (int m=5;m<=rho;m++) {
                    i64 a=1LL*R[i]*R[i], y=R[i+m-1];
                    i64 W=(y*y-a)/q, excess=W-b(m);
                    ++blocks;
                    if (excess<0) {
                        cout<<"WIN "<<q<<" "<<a<<" "<<m<<" "<<b(m)<<" "<<W<<"\n";
                        return 0;
                    }
                    ties+=excess==0;
                    if (excess<least) {
                        least=excess; best_q=q; best_a=a; best_m=m;
                    }
                }
            }
        }
        last=q;
    }
    cout<<"completed "<<lo<<" "<<last<<" moduli "<<last-lo+1
        <<" eligible "<<eligible<<" gap_tests "<<gaps<<" unit_representations "<<reps
        <<" retained_q_g_residue "<<groups<<" distinct_q_residue "<<residues
        <<" blocks "<<blocks<<" ties_in_blocks "<<ties<<"\n";
    cout<<"max_rho "<<max_rho<<" max_rho_squared_over_q "<<ratio_num<<"/"<<ratio_den<<"\n";
    if (best_q) cout<<"least_retained_excess "<<least<<" q "<<best_q
                    <<" a "<<best_a<<" m "<<best_m<<" W "<<b(best_m)+least<<"\n";
}
"""

compiler = next((p for name in ("c++", "g++", "clang++") if (p := shutil.which(name))), None)
if not compiler:
    print("NO_CXX")
else:
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp)/"scan.cpp", Path(tmp)/"scan"
        src.write_text(source)
        subprocess.run([compiler, "-std=c++17", "-O3", str(src), "-o", str(exe)], check=True)
        out = subprocess.check_output([str(exe), "10001", "1000000"], text=True)
        print(out, end="")
        if out.startswith("WIN "):
            q, a, m, N, W = map(int, out.split()[1:])
            hits = [i for i in range(N) if isqrt(a+q*i)**2 == a+q*i]
            bench = [i for i in range(N) if isqrt(1+24*i)**2 == 1+24*i]
            assert gcd(a,q)==1 and hits[m-1]==W and len(hits)>len(bench)==m-1
            print("hit_indices", hits, "roots", [isqrt(a+q*i) for i in hits])
            print("benchmark_indices", bench)
```
