```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial
import subprocess
import time

# Self-contained: build and consume the coefficient generator in this run.
src = r'''
#include <gmpxx.h>
#include <vector>
#include <iostream>
using Z=mpz_class;
using V=std::vector<Z>;
int main() {
    const int N=1024;
    std::vector<V> d(N+2,V(N+1));
    for(auto &v:d) v[0]=1;
    Z t,s,cum,prev;
    for(int m=1;m<=N;++m) {
        d[0][m]=-m*d[0][m-1];
        V h(m),w(m),tw(m),der(m);
        h[0]=1;
        for(int i=1;i<m;++i) h[i]=h[i-1]*(m-i)/i;
        for(int i=0;i<m;++i) {
            w[i]=h[i]*h[i];
            tw[i]=(2*i==m-1 ? 1:2)*w[i];
            if(i) { t=h[i]-h[i-1]; der[i]=t*t; }
        }
        for(int k=1;k<m;++k) {
            s=d[k-1][m-1]+d[k+1][m-1]-2*d[k][m-1];
            for(int i=k;i<=m-1-(k+2);++i) {
                mpz_mul(t.get_mpz_t(),d[k-1][i].get_mpz_t(),d[k+1][m-1-i].get_mpz_t());
                mpz_addmul(s.get_mpz_t(),t.get_mpz_t(),w[i].get_mpz_t());
            }
            for(int i=k+1;2*i<=m-1;++i) {
                mpz_mul(t.get_mpz_t(),d[k][i].get_mpz_t(),d[k][m-1-i].get_mpz_t());
                mpz_submul(s.get_mpz_t(),t.get_mpz_t(),tw[i].get_mpz_t());
            }
            for(int i=k+1;2*i<m;++i) {
                mpz_mul(t.get_mpz_t(),d[k][i].get_mpz_t(),d[k][m-i].get_mpz_t());
                mpz_submul(s.get_mpz_t(),t.get_mpz_t(),der[i].get_mpz_t());
            }
            d[k][m].swap(s);
        }
        if(m!=10 && m!=729 && m!=1024) continue;
        V e(m+1);
        mpz_fac_ui(e[0].get_mpz_t(),m);
        for(int i=1;i<=m;++i) e[i]=e[i-1]*(m-i+1)/(i*i);
        std::cout<<m;
        prev=0;
        for(int k=1;k<=m;++k) {
            cum=e[0];
            for(int i=k+1;i<=m;++i)
                mpz_addmul(cum.get_mpz_t(),e[i].get_mpz_t(),d[k][i].get_mpz_t());
            t=cum-prev;
            std::cout<<' '<<t.get_str(16);
            prev.swap(cum);
        }
        std::cout<<std::endl;
    }
}
'''

def hook_tail(n):
    return [1, (n-1)**2,
            (comb(n,2)-n)**2 + comb(n-1,2)**2,
            (comb(n,3)-comb(n,2))**2 + (n*(n-2)*(n-4)//3)**2 + comb(n-1,3)**2]

def tail_gain(n):
    a,b,c,d = hook_tail(n)
    v,w = b*b-a*c,c*c-b*d
    return (Fraction(v*v,a*a*w)-1)/(Fraction(b*b,a*c)-1)

def scan(n,p):
    assert len(p)==n and p[0]==p[-1]==1 and min(p)>0 and sum(p)==factorial(n)
    assert p[-1:-5:-1]==hook_tail(n)
    S=1<<192
    @lru_cache(None)
    def val(j,k):
        if not 0<=k<n: return 0
        if not j: return p[k]
        return val(j-1,k)**2-val(j-1,k-1)*val(j-1,k+1)
    def exact_gain(j,k):
        return Fraction(val(j+2,k)*val(j,k-1)*val(j,k+1),
                        val(j+1,k)*val(j+1,k-1)*val(j+1,k+1))
    def check_negative(j,a):
        if min(a)>=0: return
        k=next(k for k,v in enumerate(a) if v<0)
        t=tuple(val(j-1,i) for i in (k-1,k,k+1))
        assert t[1]**2-t[0]*t[2]==a[k]<0
        print("NEGATIVE n,k,j:",n,k+1,j,"Toda predecessor:",*(hex(v) for v in t),flush=True)
        raise ArithmeticError("negative requires independent hook reconstruction")
    def direct():
        # No division by a zero margin; also distinguishes a zero neighbor from a decrease.
        a=p[:]; best=site=None; sizes=[]; ties=bad=undefined=j=0
        while True:
            check_negative(j,a)
            adj=[0]+[a[k-1]*a[k+1] for k in range(1,n-1)]+[0]
            sq=[v*v for v in a]
            if all(3*v>=8*w for v,w in zip(sq,adj)):
                return j,sizes,best,site,bad,ties,undefined
            b=[v-w for v,w in zip(sq,adj)]
            check_negative(j+1,b)
            ties+=sum(v==w and w>0 for v,w in zip(sq,adj))
            active=[k for k in range(1,n-1) if adj[k]<sq[k] and 3*sq[k]<8*adj[k]]
            sizes.append(len(active))
            for k in active:
                if not b[k-1]*b[k+1]:
                    undefined+=1
                    continue
                g=exact_gain(j,k)
                bad+=g<=1
                if best is None or g<best: best,site=g,(n,k+1,j)
            a=b; j+=1

    lo=[0]*n; hi=lo[:]
    for k in range(1,n-1):
        q,r=divmod(S*p[k-1]*p[k+1],p[k]**2)
        lo[k],hi[k]=q,q+bool(r)
    sizes=[]; best=site=None; j=bad=0
    while True:
        if max(hi)>=S: return direct()
        active=[]
        for k in range(n-2,0,-1):
            if 8*hi[k]<=3*S: continue
            if 8*lo[k]<=3*S and 8*val(j,k-1)*val(j,k+1)<=3*val(j,k)**2: continue
            active.append(k)
        if not active:
            f0=10**12*S//max(hi)
            f1=10**12*S//max(lo)
            print("n, certification-depth floor(1e12 min R) bounds:",n,(f0,f1),flush=True)
            return j,sizes,best,site,bad,0,0
        sizes.append(len(active))
        nl=[0]*n; nh=nl[:]
        for k in range(1,n-1):
            nl[k]=lo[k]**2*(S-hi[k-1])*(S-hi[k+1])//(S*(S-lo[k])**2)
            num=hi[k]**2*(S-lo[k-1])*(S-lo[k+1])
            den=S*(S-hi[k])**2
            nh[k]=(num+den-1)//den
        if max(nh)>=S: return direct()
        for k in active:
            # Rigorous lower bound on gain, compared to the exact incumbent by cross-products.
            gn=lo[k]*(S-nh[k])
            gd=nh[k]*(S-lo[k])
            if best is not None and gn>gd and gn*best.denominator>gd*best.numerator: continue
            g=exact_gain(j,k)
            bad+=g<=1
            if best is None or g<best: best,site=g,(n,k+1,j)
        lo,hi=nl,nh; j+=1

start=time.monotonic()
previous=tail_gain(512)
assert 10**15*previous.numerator//previous.denominator==2007850618048278
print("exact minimum from earlier 342..512 scan:",previous,flush=True)
total=402337
seen=[]
with TemporaryDirectory(prefix="lis_gain_") as tmp:
    root=Path(tmp)
    (root/"rows.cc").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(root/"rows.cc"),"-o",str(root/"rows"),
                    "-l:libgmp.so.10"],check=True)
    with subprocess.Popen([str(root/"rows")],stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            m,*row=line.split()
            n=int(m); p=[int(x,16) for x in row]
            if n==10:
                assert p==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
                continue
            j,sizes,g,site,bad,ties,undefined=scan(n,p)
            if site==(n,n-1,0): assert g==tail_gain(n)
            print("n, depth, counts by depth, total, nonincreases, unit ratios, undefined:",
                  n,j,sizes,sum(sizes),bad,ties,undefined,flush=True)
            print("minimizer (n,k,j), floor(1e15 gain), below previous minimum:",
                  site,10**15*g.numerator//g.denominator,g<previous,flush=True)
            if max(g.numerator.bit_length(),g.denominator.bit_length())<4000:
                print("exact minimum gain:",g,flush=True)
            total+=sum(sizes); previous=min(previous,g); seen.append(n)
            print("elapsed seconds:",round(time.monotonic()-start,1),flush=True)
        assert proc.wait()==0
assert seen==[729,1024]
print("total unprotected comparisons over all 173 rows:",total,flush=True)
```
