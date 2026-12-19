```python
import hashlib
import math
import subprocess
import tempfile
import time
from pathlib import Path

# Independently recover the minimizing stencil without primes, CRT,
# reflection coefficients, or dyadic interval comparisons.
cpp = r'''
#include <algorithm>
#include <cstdio>
#include <vector>
#include <gmpxx.h>
using Z = mpz_class;
using V = std::vector<Z>;

int main() {
    const int N=800, K=62, M=N+K-1;
    std::vector<V> bin2(M+1), weight(M+1);
    V fac(M+1,1);
    for (int m=0;m<=M;++m) {
        if (m) fac[m]=fac[m-1]*m;
        bin2[m].resize(m/2+1);
        weight[m].resize(m/2+1);
        Z prev=0, c=1;
        for (int i=0;i<=m/2;++i) {
            bin2[m][i]=c*c;
            weight[m][i]=(c-prev)*(c-prev);
            prev=c; c*=m-i; c/=i+1;
        }
    }

    // prev and cur are u_{k-1}(m) and u_k(m), not probabilities.
    // Symmetrizing the radial Toda RHS pairs i with m+1-i.
    V prev(M+1), cur(M+1,1), tmp;
    prev[0]=1;
    for (int k=1;k<=K;++k) {
        if (k>=58) {
            Z entry=cur[N]-prev[N];
            gmp_printf("%d %Zd\n", k, entry.get_mpz_t());
        }
        if (k==K) break;
        tmp.resize(cur.size()-1);
        for (int m=0;m<(int)tmp.size();++m) {
            if (m<=k+1) {tmp[m]=fac[m]; continue;}
            Z acc=cur[m+1], t;
            for (int i=1;i<=m/2;++i) {
                mpz_mul(t.get_mpz_t(),cur[i].get_mpz_t(),cur[m+1-i].get_mpz_t());
                mpz_addmul(acc.get_mpz_t(),weight[m][i].get_mpz_t(),t.get_mpz_t());
            }
            for (int i=1;i<=m;++i) {
                mpz_mul(t.get_mpz_t(),prev[i].get_mpz_t(),tmp[m-i].get_mpz_t());
                mpz_submul(acc.get_mpz_t(),bin2[m][std::min(i,m-i)].get_mpz_t(),t.get_mpz_t());
            }
            if (acc<cur[m] || acc>fac[m]) return 1;
            tmp[m].swap(acc);
        }
        prev.swap(cur); cur.swap(tmp);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="lis-local-exact-") as td:
    path=Path(td)
    (path/"local.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17",str(path/"local.cpp"),"-lgmpxx","-lgmp",
                    "-o",str(path/"local")],check=True)
    t=time.monotonic()
    out=subprocess.check_output([str(path/"local")],text=True,timeout=265)
    print("integer Toda extraction, seconds:",round(time.monotonic()-t,2))
v=[]
for i,line in enumerate(out.splitlines(),58):
    k,x=map(int,line.split())
    assert k==i
    v.append(x)
    print(f"P[800,{k}] = {x}")
assert len(v)==5
a,b,c,d,e=v
B,C,D=b*b-a*c,c*c-b*d,d*d-c*e
p,q=(C*C-B*D)*b*d,B*D*C
assert min(B,C,D,p,q)>0
assert 10**9*p//q == 1999278932
assert 3*q < 2*p < 4*q
print("floor(10^30 R), floor(10^30 R'), floor(10^30 G):",
      10**30*c*c//(b*d),10**30*C*C//(B*D),10**30*p//q)
print("digit lengths:",[len(str(x)) for x in v])
print("SHA256 of five decimal entries joined by single ASCII commas:",
      hashlib.sha256(",".join(map(str,v)).encode("ascii")).hexdigest())
```
