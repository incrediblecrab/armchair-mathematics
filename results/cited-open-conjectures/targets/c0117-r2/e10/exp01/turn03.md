```python
from pathlib import Path
import gzip
import hashlib
import subprocess
import tempfile

import numpy as np

# Independently check the strip-count generator against Gessel's series
# throughout the scan, and retain the actual reduced fractions at the minima.
S, P = 4841, 1000003
cases = [(18,2592,172), (18,3240,211), (18,3564,230),
         (19,2888,181), (19,3610,222), (19,3971,242),
         (20,3200,190), (20,4000,233), (20,4400,255)]

def mul(a, b, length):
    return np.convolve(a, b)[:length] % P

def reciprocal(a, length):
    assert a[0] == 1
    b = np.ones(1, dtype=np.int64)
    while len(b) < length:
        h = min(length, 2 * len(b))
        corr = -mul(a[:h], b, h)
        corr[0] += 2
        b = mul(b, corr % P, h)
    return b

def gessel_reference(path):
    L = S + 40
    fac = np.ones(L+1, dtype=np.int64)
    inv = fac.copy()
    for i in range(1, L+1):
        fac[i] = fac[i-1] * i % P
    inv[L] = pow(int(fac[L]), -1, P)
    for i in range(L, 0, -1):
        inv[i-1] = inv[i] * i % P
    prev = np.zeros(L+1, dtype=np.int64)
    prev[0] = 1
    cur = inv * inv % P
    scale = fac[:S+1] ** 2 % P
    with path.open("wb") as out:
        for k in range(1, 40):
            (cur[:S+1] * scale % P).astype("<u4").tofile(out)
            if k == 39:
                break
            h = len(cur)-1
            r = np.arange(1, h+1, dtype=np.int64)
            der = r * cur[1:] % P
            rhs = mul(cur[:h], r * der % P, h)
            rhs[1:] = (rhs[1:] - mul(der[:-1], der[:-1], h-1)) % P
            nxt = rhs if k == 1 else mul(rhs, reciprocal(prev, h), h)
            prev, cur = cur, nxt

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using Z=mpz_class;
const int S=4841, P=1000003;
const int cases[][3]={{18,2592,172},{18,3240,211},{18,3564,230},
    {19,2888,181},{19,3610,222},{19,3971,242},
    {20,3200,190},{20,4000,233},{20,4400,255}};
struct Step { int dst, shift, cnt=0, idx[5], coef[5]; };
int main(){
    map<int,array<Z,40>> rows;
    for(auto &t:cases) for(int g:{0,t[2]})
        for(int s:{t[1]-1,t[1],t[1]+g,t[1]+g+1}) rows[s];
    vector<Z> central(S+1); central[0]=1;
    vector<long> cm(S+1); cm[0]=1;
    for(int s=1;s<=S;++s){
        central[s]=central[s-1]*(4*s-2)/s;
        cm[s]=mpz_fdiv_ui(central[s].get_mpz_t(),P);
    }
    FILE* f=fopen("gessel.bin","rb"); if(!f) return 1;
    for(int k=1;k<=39;++k){
        vector<uint32_t> ref(S+1);
        if(fread(ref.data(),sizeof(uint32_t),S+1,f)!=S+1) return 2;
        int N=(k+1)/2,M=k/2,odd=k%2,c=odd?0:1,e=odd?2:1;
        auto id=[&](int j,int l){return j*(M+1)+l;};
        vector<Step> steps[2];
        for(int par=0;par<2;++par)
            for(int j=0;j<=N;++j) for(int l=0;l<=M;++l){
                if(odd && ((par+N+M-j-l)&1)) continue;
                if(!odd && (l>j || (l==j && par))) continue;
                Step s{}; s.dst=id(j,l);
                s.shift=(N-j)*(N+j+c)+(M-l)*(M+l+e);
                auto add=[&](int x,int y,int w){
                    if(!odd && x<y) swap(x,y);
                    s.idx[s.cnt]=id(x,y); s.coef[s.cnt++]=w;
                };
                if(j) add(j-1,l,N-j+1);
                if(j<N) add(j+1,l,(j+1+c+N)*((odd && !j)?2:1));
                if(l) add(j,l-1,M-l+1);
                if(l<M) add(j,l+1,l+1+e+M);
                if(!odd && !l && j) add(j,l,N+1);
                steps[par].push_back(s);
            }
        vector<Z> a((N+1)*(M+1)),b(a.size());
        int top=id(N,M); a[top]=1;
        for(int r=0;r<=2*S;++r){
            if(r){
                for(auto &s:steps[r&1]){
                    auto dst=b[s.dst].get_mpz_t();
                    mpz_mul_ui(dst,a[s.idx[0]].get_mpz_t(),s.coef[0]);
                    for(int i=1;i<s.cnt;++i)
                        mpz_addmul_ui(dst,a[s.idx[i]].get_mpz_t(),s.coef[i]);
                    if(s.shift){
                        int g=gcd(r,s.shift);
                        if(mpz_tdiv_q_ui(dst,dst,(r+s.shift)/g)) return 3;
                        if(r!=g) mpz_mul_ui(dst,dst,r/g);
                    }
                }
                a.swap(b);
            }
            if(r&1) continue;
            int s=r/2;
            if(mpz_fdiv_ui(a[top].get_mpz_t(),P)!=ref[s]*cm[s]%P){
                cerr<<"Gessel mismatch "<<k<<" "<<s<<endl; return 4;
            }
            auto it=rows.find(s);
            if(it!=rows.end()){
                if(!mpz_divisible_p(a[top].get_mpz_t(),central[s].get_mpz_t())) return 5;
                mpz_divexact(it->second[k].get_mpz_t(),a[top].get_mpz_t(),central[s].get_mpz_t());
            }
        }
    }
    fclose(f);
    for(auto &row:rows)
        for(int j=39;j>0;--j) row.second[j]-=row.second[j-1];
    for(auto &t:cases) for(int g:{0,t[2]}){
        int k=t[0],m=t[1],n=m+g;
        Z A=0,B=0,D,h;
        for(int j=1;j<2*k;++j){
            A+=rows[m-1][j]*rows[n+1][2*k-j];
            B+=rows[m][j]*rows[n][2*k-j];
        }
        D=A-B; mpz_gcd(h.get_mpz_t(),D.get_mpz_t(),B.get_mpz_t());
        D/=h; B/=h;
        cout<<k<<"\t"<<m<<"\t"<<g<<"\t"<<D.get_str(16)<<"\t"<<B.get_str(16)<<"\n";
    }
}
'''

with tempfile.TemporaryDirectory(prefix="plateau-check-", dir=".") as name:
    work = Path(name)
    gessel_reference(work/"gessel.bin")
    (work/"min.cc").write_text(src)
    subprocess.run(["g++", "-O3", "-std=c++17", "min.cc", "-lgmpxx", "-lgmp", "-o", "mins"],
                   cwd=work, check=True)
    data = subprocess.check_output(["./mins"], cwd=work)

expected = [23306950691,124114536017328,15007112290,125996524618048,
            12430270072,124495829995041,20925164562,115495443634510,
            13473458460,116668262236431,11159943163,115100236965115,
            18890366467,107946374130976,12163241632,108541366782391,
            10074691830,111871281358579]
from math import gcd
pairs = [(int(line.split()[3],16), int(line.split()[4],16)) for line in data.splitlines()]
assert len(pairs) == 18 and all(gcd(a,b)==1 and 0<a<b for a,b in pairs)
assert [10**15*a//b for a,b in pairs] == expected
print("Gessel cumulative counts matched modulo", P, "at all", 39*(S+1), "entries")
print("18 exact reduced fractions; denominator bit lengths:",
      [b.bit_length() for a,b in pairs])
with tempfile.NamedTemporaryFile(prefix="lis-plateau-minima-", suffix=".tsv.gz",
                                 dir=".", delete=False) as out:
    out.write(gzip.compress(data, mtime=0))
    print("exact fractions:", Path(out.name).name)
print("TSV: decimal k,m,g; lowercase hex reduced numerator,denominator; tab-separated, LF, no header")
print("SHA256 of uncompressed TSV:", hashlib.sha256(data).hexdigest())
```
