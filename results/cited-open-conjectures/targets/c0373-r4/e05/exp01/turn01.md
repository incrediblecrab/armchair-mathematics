```python
import itertools
import math
import os
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache

N = 767
Q = 1 << 192
S = 10**12
sys.set_int_max_str_digits(0)

# F_k(t) = exp(-t) sum_n U_k(n)t^n/(n!)^2, with U_k(n) the LIS CDF count.
# Toda: F_{k+1}F_{k-1} = F_k^2 + F_k(tF_k')' - t(F_k')^2.
# Pairing terms i,j in the derivative contribution at degree n, i+j=n+1,
# gives the integer weight (binom(n,i)-binom(n,i-1))^2 for i<j.
cpp = r'''
#include <gmpxx.h>
#include <cstdio>
#include <vector>
using Z = mpz_class;
using V = std::vector<Z>;
int main() {
    constexpr int N = 767;
    std::vector<V> f(N+2, V(N+1));
    V fac(N+1), c(N+1), h(N+1), d(N+1), twice(N+1), w(N+1);
    fac[0] = 1;
    for (int k=0;k<=N+1;k++) f[k][0]=1;
    for (int n=1;n<=N;n++) {
        fac[n]=fac[n-1]*n;
        f[0][n]=fac[n];
        if(n%2) f[0][n]=-f[0][n];
    }
    Z tmp;
    for(int n=1;n<N;n++) {
        c[0]=1;
        for(int i=1;i<=n;i++) {
            c[i]=c[i-1]*(n-i+1);
            mpz_divexact_ui(c[i].get_mpz_t(),c[i].get_mpz_t(),i);
        }
        for(int i=0;i<=n;i++) {
            h[i]=c[i]*c[i];
            twice[i]=h[i]*(2*i==n ? 1:2);
            if(i) {
                tmp=c[i]-c[i-1];
                d[i]=tmp*tmp;
            }
        }
        for(int k=1;k<=n;k++) {
            V &a=f[k], &b=f[k+1], &e=f[k-1];
            Z &v=a[n+1];
            v=b[n]+e[n]-2*a[n];
            for(int i=k+2;i<=n-k;i++) {
                tmp=b[i]*e[n-i];
                mpz_addmul(v.get_mpz_t(),tmp.get_mpz_t(),h[i].get_mpz_t());
            }
            for(int i=k+1;i<=n/2;i++) {
                tmp=a[i]*a[n-i];
                mpz_submul(v.get_mpz_t(),tmp.get_mpz_t(),twice[i].get_mpz_t());
                tmp=a[i]*a[n+1-i];
                mpz_submul(v.get_mpz_t(),tmp.get_mpz_t(),d[i].get_mpz_t());
            }
        }
    }
    for(int k=N;k>=1;k--)
        for(int j=k;j<=N;j++) f[k][j]-=f[k-1][j];
    for(int n=1;n<=N;n++) {
        if(n>10 && n<513) continue;
        w[0]=fac[n];
        for(int j=1;j<=n;j++) {
            w[j]=w[j-1]*(n-j+1);
            mpz_divexact_ui(w[j].get_mpz_t(),w[j].get_mpz_t(),j*j);
        }
        std::printf("%d",n);
        for(int k=1;k<=n;k++) {
            Z p=0;
            for(int j=k;j<=n;j++)
                mpz_addmul(p.get_mpz_t(),f[k][j].get_mpz_t(),w[j].get_mpz_t());
            std::putchar(' ');
            mpz_out_str(stdout,16,p.get_mpz_t());
        }
        std::putchar('\n');
        std::fflush(stdout);
    }
}
'''

def ceildiv(x, y):
    return -((-x)//y)

def bracket(x, y, den):
    return (S*x//den, ceildiv(S*y, den))

class ExactNeeded(Exception):
    pass

def analyze(a, force_exact=False):
    n = len(a)
    if force_exact:
        b = a[:]
    else:
        lo, hi = [0]*n, [0]*n
        for i in range(1, n-1):
            t, rem = divmod(Q*a[i-1]*a[i+1], a[i]**2)
            lo[i], hi[i] = t, t+bool(rem)

    @lru_cache(None)
    def entry(r, i):
        if not 0 <= i < n:
            return 0
        if r == 0:
            return a[i]
        return entry(r-1,i)**2-entry(r-1,i-1)*entry(r-1,i+1)

    def ratio_at(r, i):
        return Fraction(entry(r,i-1)*entry(r,i+1), entry(r,i)**2)

    history, margins, failures = [], [], []
    r = 0
    prev_exact = None
    while True:
        if force_exact:
            assert min(b) >= 0
            padded = [0]+b+[0]
            prod = [padded[i]*padded[i+2] for i in range(n)]
            for i in range(n):
                if prod[i] > b[i]**2:
                    print("NEGATIVE (n,k,order), predecessors:", (n,i+1,r+1),
                          tuple(padded[i:i+3]), flush=True)
                    raise ArithmeticError("negative L entry")
            vals = [Fraction(p,x*x) if x else Fraction(0) for p,x in zip(prod,b)]
            m = max(vals)
            site = vals.index(m)
            low = Q*m.numerator//m.denominator
            high = ceildiv(Q*m.numerator,m.denominator)
            stop = 3*m <= 1
        else:
            low, high = max(lo), max(hi)
            choices = [i for i in range(n) if hi[i]>=low]
            site = (choices[0] if len(choices)==1 else
                    max(choices, key=lambda i: ratio_at(r,i)))
            if high>=Q or 3*low<=Q<3*high:
                raise ExactNeeded
            stop = 3*high<=Q

        if history:
            l, h, k = history[-1]
            gl, gh = l*(Q+l)-2*Q*high, h*(Q+h)-2*Q*low
            if force_exact:
                fails = prev_exact < 1 and 2*m > prev_exact*(1+prev_exact)
            elif gl>=0:
                fails = False
            elif gh<0:
                fails = True
            else:
                x, y = ratio_at(r-1,k-1), ratio_at(r,site)
                fails = 2*y > x*(1+x)
            if fails:
                failures.append((n,r-1,k,site+1,bracket(gl,gh,2*Q*Q)))
            margins.append((gl,gh,n,r-1,k,site+1))
        history.append((low,high,site+1))
        if stop:
            return history, margins, failures
        if force_exact:
            prev_exact = m
            b = [x*x-p for x,p in zip(b,prod)]
        else:
            nl, nh = [0]*n, [0]*n
            for i in range(1,n-1):
                l,h = lo[i],hi[i]
                nl[i] = l*l*(Q-hi[i-1])*(Q-hi[i+1])//(Q*(Q-l)**2)
                nh[i] = ceildiv(h*h*(Q-lo[i-1])*(Q-lo[i+1]),Q*(Q-h)**2)
            lo,hi = nl,nh
        r += 1

start = time.monotonic()
histories, margins, failures, fallbacks = {}, [], [], []
with tempfile.TemporaryDirectory() as td:
    src, exe = os.path.join(td,"t.cpp"), os.path.join(td,"t")
    with open(src,"w") as out:
        out.write(cpp)
    subprocess.run(["c++","-O3","-std=c++17",src,"-lgmpxx","-lgmp","-o",exe],check=True)
    with subprocess.Popen([exe],stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            ns,*fields = line.split()
            n = int(ns)
            a = [int(x,16) for x in fields]
            assert len(a)==n and min(a)>0 and sum(a)==math.factorial(n)
            assert a[0]==a[-1]==1
            if n>=2:
                assert a[1]==math.comb(2*n,n)//(n+1)-1 and a[-2]==(n-1)**2
            if n<=10:
                if n==10:
                    assert a==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
                continue
            try:
                hist, gap, bad = analyze(a)
            except ExactNeeded:
                fallbacks.append(n)
                hist, gap, bad = analyze(a,True)
            histories[n]=hist
            margins.extend(gap)
            failures.extend(bad)
            if n in (513,640,767):
                print("processed through",n,"elapsed seconds",int(time.monotonic()-start),flush=True)
        assert proc.wait()==0

assert list(histories)==list(range(513,768))
print("complete rows",len(histories),"bound comparisons",len(margins),
      "bound failures",len(failures),"exact row fallbacks",fallbacks)
for bad in failures:
    print("FAILED (n,r,k_r,k_next,slack interval / 10^12)",bad)
print("first stopping order -> inclusive n range")
for s, group in itertools.groupby(histories,key=lambda n:len(histories[n])-1):
    ns=list(group)
    print(s,ns[0],ns[-1],len(ns))
    for n in sorted({ns[0],ns[-1]}):
        print(" boundary n",n,"(r,k,M interval / 10^12)",
              [(r,k,bracket(l,h,Q)) for r,(l,h,k) in enumerate(histories[n])
               if r in {0,s-1,s}])
by_order=defaultdict(list)
for row in margins:
    by_order[row[3]].append(row)
for r, batch in sorted(by_order.items()):
    low=min(x[0] for x in batch)
    high=min(x[1] for x in batch)
    contenders=[x[2:] for x in batch if x[0]<=high]
    print("r",r,"comparisons",len(batch),"minimum slack interval / 10^12",
          bracket(low,high,2*Q*Q),"attainment candidates (n,r,k_r,k_next)",contenders)
```
