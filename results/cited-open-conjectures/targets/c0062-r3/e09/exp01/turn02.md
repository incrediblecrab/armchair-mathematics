```python
import os, sys, tempfile, subprocess, shutil, time
from pathlib import Path

wd = Path(tempfile.mkdtemp(prefix="rectangle-ct-"))
print("workspace:", wd, flush=True)
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Z = mpz_class;

void emit(const Z& v, unsigned w) {
    size_t s=w/8, count=0;
    vector<unsigned char> data((mpz_sizeinbase(v.get_mpz_t(),2)/w+2)*s);
    mpz_export(data.data(), &count, -1, s, -1, 0, v.get_mpz_t());
    Z base=Z(1)<<w, mid=base/2, c;
    int carry=0, sign=sgn(v);
    if (!count) cout << "0 ";
    for (size_t j=0;j<count;++j) {
        mpz_import(c.get_mpz_t(),1,-1,s,-1,0,data.data()+j*s);
        c+=carry;
        carry=(c>=mid);
        if(carry) c-=base;
        cout << (sign*c) << " ";
    }
    if(carry) cout << sign;
    cout << "\n";
}

int main(int argc,char** argv) {
    int a=atoi(argv[1]), k=atoi(argv[2]), n=3*a;
    int lg=0; for(int z=n+1;z;z>>=1) ++lg;
    // The numerator without hooks has l1 norm <= 2^(6k+2n)(n+1)^3.
    unsigned w=8*((6*k+2*n+3*lg+12)/8+1);
    vector<vector<Z>> G(n+1);
    for(int m=0;m<=n;++m) {
        G[m].resize(m+1); G[m][0]=G[m][m]=1;
        for(int r=1;r<m;++r) G[m][r]=G[m-1][r-1]+(G[m-1][r]<<(r*w));
    }
    vector<Z> L(2*k+1); L[k]=1;
    for(int s=0;s<k;++s) for(int h:{-1,1}) {
        auto tmp=L;
        for(int i=0;i<=2*k;++i)
            if(i+h>=0 && i+h<=2*k) tmp[i+h]-=(L[i]<<(s*w));
        L.swap(tmp);
    }
    map<array<int,3>,Z> triples;
    map<pair<int,int>,Z> weights;
    auto delta=[&](int e,int f)->const Z& {
        auto it=weights.find({e,f});
        if(it!=weights.end()) return it->second;
        Z v=0;
        for(int d=-k;d<=k;++d) {
            array<int,3> h={abs(d),abs(e-d),abs(f+d)};
            sort(h.begin(),h.end());
            if(h[2]>k) continue;
            auto p=triples.try_emplace(h);
            if(p.second) p.first->second=L[k+h[0]]*L[k+h[1]]*L[k+h[2]];
            v+=p.first->second;
        }
        return weights.emplace(make_pair(e,f),move(v)).first->second;
    };
    emit(delta(0,0),w);
    vector<vector<Z>> T(n+1);
    for(int i=0;i<=n;++i) {
        T[i].resize(min(i,n-i)+1);
        for(int j=0;j<=min(i,n-i);++j) {
            int z=n-i-j;
            if(z<a-2*k) continue;
            for(int u=max(j,(i+j+1)/2);u<=min({i,i+j-z,a+2*k});++u) {
                int v=i+j-u;
                int mult=(u==z ? 1 : (u==v || v==z ? 3 : 6));
                Z m=mult*delta(a-u,a-v);
                mpz_addmul(T[i][j].get_mpz_t(),m.get_mpz_t(),G[i-j][u-j].get_mpz_t());
            }
        }
    }
    for(int b=0;b<=n/2;++b) {
        int p=n-b;
        Z ct=0, wt;
        for(int i=b;i<=p;++i) for(int j=0;j<=b;++j) {
            if(T[i][j]==0) continue;
            wt=G[p-b][i-b]*G[b][j];
            mpz_addmul(ct.get_mpz_t(),wt.get_mpz_t(),T[i][j].get_mpz_t());
        }
        emit(ct,w);
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "no native compiler"
build = subprocess.run([compiler, "-O2", "-std=c++17", "-x", "c++", "-", "-o",
                        str(wd/"rect"), "-lgmpxx", "-lgmp"], input=src, text=True,
                       capture_output=True)
print("GMP build:", build.returncode, build.stderr[:2000], flush=True)
assert build.returncode == 0

py = r'''
from collections import Counter
from functools import cache
from pathlib import Path
import math, subprocess, time

def apply_factors(p, ex):
    for h,v in sorted(ex.items()):
        for _ in range(v):
            u=p+[0]*h
            for i,c in enumerate(p):
                u[i+h]-=c
            p=u
    for h,v in sorted(ex.items(), reverse=True):
        for _ in range(-v):
            p=p[:]
            for i in range(h,len(p)):
                p[i]+=p[i-h]
            assert len(p)>h and not any(p[-h:]), ("inexact polynomial division", h)
            del p[-h:]
    return p

@cache
def fac(n):
    ex=Counter(range(1,n+1))
    ex[1]-=n
    return apply_factors([1],ex)

def scan(a,k):
    n=3*a
    lines=subprocess.check_output([str(Path(__file__).with_name("rect")),str(a),str(k)])
    rows=[list(map(int,s.split())) for s in lines.splitlines()]
    assert len(rows)==n//2+2
    de=Counter(range(1,3*k+1))
    for h in range(1,k+1):
        de[h]-=3
    de[k]+=2
    de[2*k]-=1
    de[3*k]-=1
    # Certify the factorization of the actual CT[Delta] before using it.
    assert apply_factors([6],de)==rows[0]
    ex=Counter(k*j+r for j in range(3) for r in range(1,a+1))
    ex[1]-=n
    ex.subtract(de)
    stat=Counter()
    lows=[]
    for b,ct in enumerate(rows[1:]):
        p=apply_factors(ct,ex)
        assert all(v%6==0 for v in p)
        c=[v//6 for v in p]
        if b==0: assert c==[0]*(n*k)+fac(n)
        U=n*k+math.comb(n-b,2)+math.comb(b,2)
        assert len(c)==U+1 and c[-1]==1, (a,b,k,"upper edge")
        lo=next(i for i,v in enumerate(c) if v)
        lows.append(lo)
        stat.update(cases=1, positive=sum(v>0 for v in c), zero=c.count(0),
                    gaps=c[lo:].count(0), nonunit_low=int(c[lo]!=1))
        neg=[(i,x) for i,x in enumerate(c) if x<0]
        if neg:
            raise ArithmeticError(("negative",a,b,k,neg[:8]))
        if (a,b,k) in [(5,6,5),(12,14,13),(20,23,21),(20,30,21)]:
            d=(lo+U)//2
            print("sample a,b,k,lo,Alo,U,d,A:",a,b,k,lo,c[lo],U,d,c[d],flush=True)
    if a==20 and k==21: print("a=20 k=21 lower edges:",lows,flush=True)
    return stat

def batch(start,end):
    total=Counter()
    for a in range(start,end+1):
        st=time.monotonic()
        v=Counter()
        for k in sorted({2,3,4,a-1,a,a+1}):
            v.update(scan(a,k))
        print("a",a,dict(v),"sec",round(time.monotonic()-st,2),flush=True)
        total.update(v)
    print("batch total",dict(total),flush=True)
'''
(wd/"scan.py").write_text(py)
sys.path.insert(0,str(wd))
import scan
scan.batch(5,10)
```
