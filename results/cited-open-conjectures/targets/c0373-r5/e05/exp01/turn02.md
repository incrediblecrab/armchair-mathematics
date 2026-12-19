```python
import os, tempfile, subprocess, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="lis_gain_"))
print("workspace:", work, flush=True)
src = r'''
#include <gmpxx.h>
#include <vector>
#include <iostream>
#include <cstdlib>
using Z = mpz_class;
using V = std::vector<Z>;
int main(int argc, char **argv) {
    int N=std::atoi(argv[1]);
    std::vector<bool> want(N+1,false);
    for(int i=2;i<argc;++i) want[std::atoi(argv[i])]=true;
    std::vector<V> d(N+2,V(N+1));
    for(auto &row:d) row[0]=1;
    Z tmp,s,cum,prev;
    for(int m=1;m<=N;++m) {
        d[0][m]=-m*d[0][m-1];
        V h(m),w(m),tw(m),der(m);
        h[0]=1;
        for(int i=1;i<m;++i) h[i]=h[i-1]*(m-i)/i;
        for(int i=0;i<m;++i) {
            w[i]=h[i]*h[i];
            tw[i]=(2*i==m-1 ? 1:2)*w[i];
            if(i) { tmp=h[i]-h[i-1]; der[i]=tmp*tmp; }
        }
        for(int k=1;k<m;++k) {
            s=d[k-1][m-1]+d[k+1][m-1]-2*d[k][m-1];
            for(int i=k;i<=m-1-(k+2);++i) {
                mpz_mul(tmp.get_mpz_t(),d[k-1][i].get_mpz_t(),d[k+1][m-1-i].get_mpz_t());
                mpz_addmul(s.get_mpz_t(),tmp.get_mpz_t(),w[i].get_mpz_t());
            }
            for(int i=k+1;2*i<=m-1;++i) {
                mpz_mul(tmp.get_mpz_t(),d[k][i].get_mpz_t(),d[k][m-1-i].get_mpz_t());
                mpz_submul(s.get_mpz_t(),tmp.get_mpz_t(),tw[i].get_mpz_t());
            }
            for(int i=k+1;2*i<m;++i) {
                mpz_mul(tmp.get_mpz_t(),d[k][i].get_mpz_t(),d[k][m-i].get_mpz_t());
                mpz_submul(s.get_mpz_t(),tmp.get_mpz_t(),der[i].get_mpz_t());
            }
            d[k][m].swap(s);
        }
        if(want[m]) {
            V e(m+1);
            mpz_fac_ui(e[0].get_mpz_t(),m);
            for(int i=1;i<=m;++i) e[i]=e[i-1]*(m-i+1)/(i*i);
            std::cout << m;
            prev=0;
            for(int k=1;k<=m;++k) {
                cum=e[0];
                for(int i=k+1;i<=m;++i)
                    mpz_addmul(cum.get_mpz_t(),e[i].get_mpz_t(),d[k][i].get_mpz_t());
                tmp=cum-prev;
                std::cout << ' ' << tmp.get_str(16);
                prev.swap(cum);
            }
            std::cout << std::endl;
        }
    }
}
'''
(work/"rows.cc").write_text(src)
subprocess.run(["c++","-O3","-std=c++17",str(work/"rows.cc"),"-o",str(work/"rows"),"-l:libgmp.so.10"],check=True)

scan = r'''
from math import factorial
from functools import lru_cache
import sys, time, subprocess
from pathlib import Path
from collections import Counter
S=1<<192
T=10**15
def ceildiv(a,b): return -((-a)//b)
def less(g,h): return g[0]*h[1]<h[0]*g[1]

def analyze(n,p):
    assert len(p)==n and p[0]==p[-1]==1 and min(p)>0 and sum(p)==factorial(n)
    if n==10:
        assert p==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
    @lru_cache(None)
    def val(j,k):
        if not 0<=k<n: return 0
        if not j: return p[k]
        return val(j-1,k)**2-val(j-1,k-1)*val(j-1,k+1)
    def gain(j,k):
        a=val(j,k-1)*val(j,k+1)
        b=val(j+1,k-1)*val(j+1,k+1)
        return (val(j+2,k)*a,b*val(j+1,k),n,k+1,j)
    def direct():
        # Includes R=1: iterate the actual row, without dividing by the zero margin.
        a=p[:]; best=None; num=bad=ties=0; j=0
        while True:
            for k,v in enumerate(a):
                if v<0:
                    u,v0,w=(val(j-1,i) for i in (k-1,k,k+1))
                    print("NEGATIVE n,k,j",n,k+1,j,"predecessor triple (hex)",*(hex(x) for x in (u,v0,w)),flush=True)
                    raise ArithmeticError("independent hook-length reconstruction needed")
            adj=[0]+[a[k-1]*a[k+1] for k in range(1,n-1)]+[0]
            sq=[v*v for v in a]
            if all(3*v>=8*w for v,w in zip(sq,adj)): return j,num,bad,ties,best
            b=[v-w for v,w in zip(sq,adj)]
            for k in range(1,n-1):
                if adj[k] and sq[k]==adj[k]: ties+=1
                if adj[k]<sq[k] and 3*sq[k]<8*adj[k] and min(b[k-1:k+2])>0:
                    g=gain(j,k)
                    num+=1; bad+=g[0]<=g[1]
                    if best is None or less(g,best): best=g
            a=b; j+=1

    lo=[0]*n; hi=lo[:]
    for k in range(1,n-1):
        den=p[k]**2
        q,r=divmod(S*p[k-1]*p[k+1],den)
        lo[k]=q; hi[k]=q+bool(r)
    # Bounds are on x=1/R. All products, comparisons and roundings are integer operations.
    j=num=bad=0; candidates=[]; cutoff=None
    while True:
        if max(hi)>=S: return direct()
        active=[]
        for k in range(1,n-1):
            if 8*hi[k]<=3*S: continue
            if 8*lo[k]<=3*S and 8*val(j,k-1)*val(j,k+1)<=3*val(j,k)**2: continue
            active.append(k)
        if not active: break
        nl=[0]*n; nh=nl[:]
        for k in range(1,n-1):
            nl[k]=lo[k]**2*(S-hi[k-1])*(S-hi[k+1])//(S*(S-lo[k])**2)
            nh[k]=ceildiv(hi[k]**2*(S-lo[k-1])*(S-lo[k+1]),S*(S-hi[k])**2)
        if max(nh)>=S: return direct()
        for k in active:
            if not nl[k]: return direct()
            num+=1
            g0=T*lo[k]*(S-nh[k])//(nh[k]*(S-lo[k]))
            g1=ceildiv(T*hi[k]*(S-nl[k]),nl[k]*(S-hi[k]))
            if g0<=T:
                g=gain(j,k); bad+=g[0]<=g[1]
            if cutoff is None or g0<=cutoff:
                candidates.append((g0,j,k))
                cutoff=g1 if cutoff is None else min(cutoff,g1)
        lo,hi=nl,nh; j+=1
    best=None
    for low,d,k in candidates:
        if low<=cutoff:
            g=gain(d,k)
            assert g[1]>0 and low<=T*g[0]//g[1]<=cutoff
            if best is None or less(g,best): best=g
    val.cache_clear()
    return j,num,bad,0,best

def run(ns):
    root=Path(__file__).parent
    t=time.monotonic(); hist=Counter(); count=bad=ties=0; best=None; seen=[]
    with subprocess.Popen([str(root/"rows"),str(max(ns)),*map(str,ns)],stdout=subprocess.PIPE) as proc:
        for line in proc.stdout:
            m,*row=line.split(); n=int(m)
            j,q,b,e,g=analyze(n,[int(x,16) for x in row])
            if n==10:
                print("paper row n=10 matched",flush=True); continue
            hist[j]+=1; count+=q; bad+=b; ties+=e; seen.append(n)
            if g and (best is None or less(g,best)): best=g
            if n in (342,384,416,448,480,512,729,1024) or n==max(ns):
                print("n,depth,comparisons,(worst n,k,j),floor(1e15*gain),elapsed",
                      n,j,q,g[2:] if g else None,T*g[0]//g[1] if g else None,round(time.monotonic()-t,1),flush=True)
        assert proc.wait()==0
    assert seen==sorted(set(ns)-{10})
    print("ALL rows",len(seen),"depth histogram",dict(hist),"comparisons",count,"nonincreases",bad,
          "unit ratios",ties,"global minimizer",best[2:] if best else None,
          "scaled floor",T*best[0]//best[1] if best else None,flush=True)
if __name__=="__main__": run(list(map(int,sys.argv[1:])))
'''
(work/"scan.py").write_text(scan)
subprocess.run([os.sys.executable,str(work/"scan.py"),"10",*map(str,range(342,513))],check=True)
```
