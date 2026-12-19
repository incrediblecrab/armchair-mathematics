```python
from math import log
from pathlib import Path
from subprocess import run, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic

# Follow fixed slopes across k = 2 sqrt(n), where the shifted-row
# surrogate can change sign under L. Compute actual and surrogate
# stencils separately; only an actual negative is a counterexample.
src = r"""
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cstdlib>
using Z = mpz_class;
int main(int argc, char **argv) {
    long n=std::atol(argv[1]), lo=std::atol(argv[2]), hi=std::atol(argv[3]);
    long cnt=hi-lo+1;
    std::vector<std::vector<Z>> f(cnt,std::vector<Z>(n+1)), g=f;
    std::vector<Z> ans(cnt),w(n+1),bin(n/2+1);
    mpz_fac_ui(w[0].get_mpz_t(),n);
    for(long m=1;m<=n;m++){
        w[m]=w[m-1]*(n-m+1);
        mpz_divexact_ui(w[m].get_mpz_t(),w[m].get_mpz_t(),m*m);
    }
    for(long t=0;t<cnt;t++){
        long h=lo+t;
        f[t][h+1]=h+1; g[t][h+1]=-1;
        ans[t]=w[0]-w[h+1];
    }
    Z bc,z,x,y,s,v;
    for(long m=lo+2;m<=n;m++){
        bc=1;
        for(long i=1;i<=m/2;i++){
            bc*=m+1-i;
            mpz_divexact_ui(bc.get_mpz_t(),bc.get_mpz_t(),i);
            if(i>lo) bin[i]=bc*bc;
        }
        for(long t=0;t<cnt && lo+t+2<=m;t++){
            long h=lo+t;
            auto &F=f[t]; auto &G=g[t];
            s=F[m-1]*(-m*m*(4*m-6)); v=0;
            for(long i=h+1;i<(m+1)/2;i++){
                long l=m-i;
                z=bin[i]*F[i];
                x=z*F[l];
                mpz_addmul_ui(s.get_mpz_t(),x.get_mpz_t(),12*i*l-4*m);
                mpz_addmul(v.get_mpz_t(),z.get_mpz_t(),G[l].get_mpz_t());
                y=bin[i]*G[i];
                mpz_addmul(v.get_mpz_t(),y.get_mpz_t(),F[l].get_mpz_t());
            }
            long i=m/2;
            if(2*i==m && i>h){
                z=bin[i]*F[i]; x=z*F[i];
                mpz_addmul_ui(s.get_mpz_t(),x.get_mpz_t(),6*i*i-2*m);
                mpz_addmul(v.get_mpz_t(),z.get_mpz_t(),G[i].get_mpz_t());
            }
            long den=m*((m-1)*(m-1)-h*h);
            if(!mpz_divisible_ui_p(s.get_mpz_t(),den)) return 2;
            mpz_divexact_ui(F[m].get_mpz_t(),s.get_mpz_t(),den);
            v=-v-F[m];
            if(!mpz_divisible_ui_p(v.get_mpz_t(),m)) return 3;
            mpz_divexact_ui(G[m].get_mpz_t(),v.get_mpz_t(),m);
            mpz_addmul(ans[t].get_mpz_t(),w[m].get_mpz_t(),G[m].get_mpz_t());
        }
    }
    for(long t=1;t<cnt;t++){
        Z p=ans[t]-ans[t-1];
        if(p<=0 || p>w[0]) return 4;
        std::cout << p.get_str(16) << '\n';
    }
}
"""

def surrogate_stencil(n, lo, hi):
    from math import factorial
    w = [factorial(n)]
    for i in range(1,n+1):
        w.append(w[-1]*(n-i+1)//(i*i))
    row = []
    for k in range(lo,hi+1):
        c, v = 1, w[k]
        for d in range(k,n):
            c = -c*(2*d)*(2*d+1)//((d+1-k)*(d+k))
            v += c*w[d+1]
        row.append(v)
    return row

def log2floor(a,b):
    if not a:
        return "-inf"
    e = a.bit_length()-b.bit_length()
    return e-int(a < b<<e if e>=0 else a<<(-e) < b)

def step(row):
    return [v*v-u*w for u,v,w in zip(row,row[1:],row[2:])]

start = monotonic()
with TemporaryDirectory() as tmp:
    cc, exe = Path(tmp)/"cdf.cc", Path(tmp)/"cdf"
    cc.write_text(src)
    build = run(["c++","-O2",str(cc),"-lgmpxx","-lgmp","-o",str(exe)],
                stderr=PIPE,text=True)
    if build.returncode:
        print("GMP build failed:",build.stderr[:1500])
        raise SystemExit
    J = 6
    for n,b in [(432,16),(576,12),(768,16),(1024,16),(1152,16),
                (1536,24),(2304,24)]:
        k = n//b
        lo,hi = k-J-1,k+J+1
        try:
            out = run([str(exe),str(n),str(lo-1),str(hi)],check=True,
                      stdout=PIPE,timeout=max(1,277-(monotonic()-start))).stdout
        except TimeoutExpired:
            print("time budget at n,k =",n,k,"no result for that stencil",flush=True)
            break
        row = [int(q,16) for q in out.splitlines()]
        srow = surrogate_stencil(n,lo,hi)
        assert len(row)==len(srow)==hi-lo+1
        assert all(0<x<=y for x,y in zip(row,srow))
        c = k-lo
        error = log2floor(srow[c]-row[c],row[c])
        surrogate_negative = None
        for j in range(1,J+2):
            snext = step(srow)
            bad = [i for i,v in enumerate(snext) if v<0]
            if bad:
                i = min(bad,key=lambda i: abs(lo+j+i-k))
                A,B = srow[i+1]**2,srow[i]*srow[i+2]
                surrogate_negative = (j,lo+j+i,10**6*A//B)
                break
            srow = snext
        prev = None
        for j in range(J+1):
            if min(row)<0:
                i = next(i for i,v in enumerate(row) if v<0)
                print("ACTUAL NEGATIVE n,k,j",n,lo+j+i,j,
                      "floor(log2(abs))",(-row[i]).bit_length()-1,
                      "residue mod 1000000007",row[i]%1000000007,flush=True)
                raise SystemExit
            i = k-lo-j
            A,B = row[i]**2,row[i-1]*row[i+1]
            assert B>0
            q = 10**6*A//B
            if j==0:
                initial = q
                if n==432:
                    assert q==2239061
            passes = q>=2618034 or (q==2618033 and (2*A-3*B)**2>=5*B*B)
            if passes or j==J:
                print("n,k",n,k,"floor_log2(excess/P)",error,
                      "surrogate first stencil negative (depth,k,micro_rho_parent)",
                      surrogate_negative,"actual (micro_rho0,first_R,prev,stop)",
                      (initial,j if passes else "MISS",prev,q),
                      "n*Kstop/2^j",round(n*log(A/B)/2**j,6),
                      "seconds",round(monotonic()-start,1),flush=True)
                break
            prev,row = q,step(row)
```
