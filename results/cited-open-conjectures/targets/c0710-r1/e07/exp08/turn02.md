```python
# Reconstruct the logged root-width-bounded source list, without a step cutoff.
# For five increasing roots, one of the first/last triples has at most half
# their root diameter. Its index span k is <=13: the first half accounts
# for <=1/2 the squared diameter, and the last half for <=3/4 of it.
import os, shutil, subprocess, tempfile
from collections import Counter
from math import gcd, isqrt

cpp = r"""
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
using U = uint32_t;
constexpr int H=13580;
struct Table { int m; vector<U> rows; };
I root(I n) {
    if(n<0) return -1;
    I x=sqrt((double)n);
    while(x*x>n) --x;
    while((x+1)*(x+1)<=n) ++x;
    return x;
}
int main() {
    for(int k=2;k<=13;++k) for(int j=1;j<k;++j) {
        vector<int> ls;
        for(int l=k-18;l<0;++l) ls.push_back(l);
        for(int l=k+1;l<=18;++l) ls.push_back(l);
        int half=18-k;
        U side=(U(1)<<half)-1;
        vector<Table> tabs;
        for(int m: {64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53}) {
            vector<int> sq(m);
            for(int i=0;i<m;++i) sq[i*i%m]=1;
            Table t{m,vector<U>(m*(H+1))};
            for(I w=0;w<m;++w) {
                U *row=&t.rows[w*(H+1)];
                for(I e=0;e<m;++e) {
                    I p=(j*w*w-k*e*e)%m;
                    I q=(4*w*e*(w-e)*(k*e-j*w))%m;
                    U mask=0;
                    for(unsigned b=0;b<ls.size();++b)
                        if(sq[((p*p+q*ls[b])%m+m)%m]) mask|=U(1)<<b;
                    row[e]=mask;
                }
                for(int n=m;n<H+1;n*=2)
                    copy_n(row,min(n,H+1-n),row+n);
            }
            tabs.push_back(move(t));
        }
        vector<U> masks(H+1);
        for(I w=2;w<=H;++w) {
            int lo=j*w/k+1, hi=root((j*w*w-1)/k);
            if(lo>hi) continue;
            bool first=true;
            for(const auto &t:tabs) {
                const U *row=&t.rows[(w%t.m)*(H+1)];
                if(first) {copy(row+lo,row+hi+1,masks.begin()+lo); first=false;}
                else for(int e=lo;e<=hi;++e) masks[e]&=row[e];
            }
            for(I e=lo;e<=hi;++e) {
                U mask=masks[e], left=mask&side, right=mask>>half;
                if(!((left&(left-1))|(right&(right-1)))) continue;
                if(gcd(e,w)!=1) continue;
                // The three roots are P, P+D*e, P+D*w with D=2*(k*e-j*w).
                I D=2*(k*e-j*w), P=j*w*w-k*e*e, Q=2*w*e*(w-e)*D;
                for(int h=0;h<2;++h) {
                    U bits=h?right:left;
                    if(!(bits&(bits-1))) continue;
                    vector<int> extra;
                    while(bits) {
                        int b=__builtin_ctz(bits); bits&=bits-1;
                        int l=ls[b+h*half];
                        I n=P*P+Q*l, x=root(n);
                        if(x>0 && x*x==n) extra.push_back(l);
                    }
                    for(unsigned a=0;a<extra.size();++a)
                        for(unsigned b=a+1;b<extra.size();++b) {
                            int l=extra[a], m=extra[b];
                            I x=root(P*P+Q*l), y=root(P*P+Q*m);
                            I g=gcd(D,gcd(abs(x-P),abs(y-P)));
                            if((max(P+D*w,y)-min(P,x))/g<=2*H)
                                cout<<P<<" "<<Q<<" "<<j<<" "<<k<<" "<<l<<" "<<m<<"\n";
                        }
                }
            }
        }
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    src, exe = (os.path.join(td, s) for s in ("src.cc", "width"))
    with open(src, "w") as f:
        f.write(cpp)
    subprocess.run([shutil.which("c++") or "g++", "-O3", "-std=c++17",
                    src, "-o", exe], check=True)
    rows = subprocess.check_output([exe], text=True).splitlines()

blocks = set()
quints = set()
for row in rows:
    p, q, j, k, l, m = map(int, row.split())
    ns = sorted([0,j,k,l,m])
    a = p*p+q*ns[0]
    g = gcd(a,q)
    A,B = a//g,q//g
    ns = tuple(n-ns[0] for n in ns)
    xs = [isqrt(A*(A+B*n)) for n in ns]
    assert all(x*x == A*(A+B*n) for n,x in zip(ns,xs))
    assert (xs[-1]-xs[0])//gcd(*(x-xs[0] for x in xs[1:])) <= 27160
    quints.add((A,B,ns))
    blocks.add((A,B))
print("width-bounded quintets / distinct first-hit source slopes:",
      len(quints), len(blocks))
print("source slopes A/B (rebuild squares as A*(A+B*n)):")
print(" ".join(f"{a}/{b}" for a,b in sorted(blocks)))
print("19-term source hit counts:", sorted(Counter(
    sum(isqrt(a*(a+b*n))**2 == a*(a+b*n) for n in range(19))
    for a,b in blocks).items()))
```
