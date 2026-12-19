```python
from itertools import combinations
from functools import lru_cache
from math import comb, prod
from collections import Counter
import ctypes
import os
import signal
import subprocess
import tempfile
from time import monotonic
import sympy as sp

# Reversing a gap pattern J and replacing a by -d-a interchanges the
# left and right products. The polynomial changes only by (-1)^d.
# Hence one interpolated resultant can certify both translated shapes.
X = sp.Symbol("X")
LIMIT = 2**20
def lin(v,b):
    return [b*v[0], *(x+b*y for x,y in zip(v,v[1:])), v[-1]]

def table(A,d,scale):
    v = [1]
    for j in range(d):
        v = lin(v,A+scale*(j+1))
    T = []
    for j in range(d+1):
        u = A+scale*j
        w = lin(v,-(2*u*u//scale))
        T.append(w if j%2==0 else [-x for x in w])
        if j<d:
            b = A+scale*(j+1)
            q = [v[-1]]
            for x in v[-2:0:-1]:
                q.append(x-b*q[-1])
            assert v[0] == b*q[-1]
            v = lin(q[::-1], -u)
    return T

def pol(T,J):
    v = list(map(sum,zip(*(T[j] for j in J))))
    while v and not v[-1]:
        v.pop()
    return v

def sym(v):
    return sp.Poly.from_list(v[::-1],X,domain=sp.ZZ)

def symres(v):
    P = sym(v)
    return int(P.resultant(P-P.shift(-1)))

def nullity(v,m,step):
    if not v: return 2*m-1
    if len(v)==1: return m
    P = sym(v)
    return m+1-len(v)+P.gcd(P.shift(-step)).degree()

# Optional local GMP accelerator for the same integer subresultant PRS.
src = r'''
#include <gmpxx.h>
#include <vector>
#include <string>
#include <sstream>
using Z=mpz_class;
using V=std::vector<Z>;
static Z power(const Z& a,unsigned n){
    Z r; mpz_pow_ui(r.get_mpz_t(),a.get_mpz_t(),n); return r;
}
static V prem(V a,const V& b){
    int e=int(a.size())-int(b.size())+1;
    while(a.size()>=b.size()){
        size_t k=a.size()-b.size();
        Z lc=std::move(a.back()); a.pop_back();
        for(auto& x:a) x*=b.back();
        for(size_t i=0;i+1<b.size();++i)
            mpz_submul(a[k+i].get_mpz_t(),lc.get_mpz_t(),b[i].get_mpz_t());
        while(!a.empty() && a.back()==0) a.pop_back();
        --e;
    }
    if(e && !a.empty()){
        Z z=power(b.back(),e); for(auto& x:a) x*=z;
    }
    return a;
}
static Z resultant(const V& f){
    V g(f.size()-1);
    for(unsigned j=1;j<f.size();++j){
        unsigned long bin=1;
        for(unsigned i=0;i<j;++i){
            if((j-i)%2)
                mpz_addmul_ui(g[i].get_mpz_t(),f[j].get_mpz_t(),bin);
            else
                mpz_submul_ui(g[i].get_mpz_t(),f[j].get_mpz_t(),bin);
            bin=bin*(j-i)/(i+1);
        }
    }
    Z lc=g.back(), c=-lc;
    V h=prem(f,g);
    while(!h.empty()){
        unsigned d=g.size()-h.size();
        Z nc=power(-h.back(),d);
        if(d>1){
            Z den=power(c,d-1);
            mpz_divexact(nc.get_mpz_t(),nc.get_mpz_t(),den.get_mpz_t());
        }
        if(h.size()==1) return -nc;
        Z b=-lc*power(c,d);
        V hh=prem(g,h);
        for(auto& x:hh)
            mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),b.get_mpz_t());
        g=std::move(h); h=std::move(hh); lc=g.back(); c=std::move(nc);
    }
    return g.size()==1 ? Z(-c) : Z(0);
}
extern "C" const char* evalres(const char* data){
    std::istringstream in(data); std::string s; V f;
    while(in>>s) f.emplace_back(s,16);
    static std::string out;
    out=resultant(f).get_str(16); return out.c_str();
}
'''
tmp = tempfile.TemporaryDirectory()
cc = os.path.join(tmp.name,"prs.cc")
so = os.path.join(tmp.name,"prs.so")
with open(cc,"w") as f:
    f.write(src)
try:
    built = subprocess.run(["c++","-std=c++17","-O2","-shared","-fPIC",cc,
                            "-lgmpxx","-lgmp","-o",so],capture_output=True,timeout=12)
    native = built.returncode==0
except (FileNotFoundError,subprocess.TimeoutExpired):
    native = False
if native:
    lib = ctypes.CDLL(so)
    lib.evalres.argtypes = [ctypes.c_char_p]
    lib.evalres.restype = ctypes.c_char_p
    def res(v):
        return int(lib.evalres(" ".join(format(x,"x") for x in v).encode()),16)
else:
    res = symres

for d in (9,13,16,24,26):
    for J in ((0,3,d),(0,3,7,d)):
        for t in (0,1,7,30):
            v = pol(table(t,d,1),J)
            if len(v)>2: assert res(v)==symres(v)
            rev = tuple(d-u for u in J[::-1])
            assert pol(table(-d-t,d,1),rev)==[(-1)**d*x for x in v]
print("validated resultant backend:", "GMP" if native else "SymPy",flush=True)

def diag(v):
    u = []
    while v:
        u.append(v[-1])
        v = [y-x for x,y in zip(v,v[1:])]
    while u and u[-1]==0:
        u.pop()
    return u

def one_sign(u):
    return bool(u and u[0] and (all(z>=0 for z in u) or all(z<=0 for z in u)))

def shift_ok(u,b):
    if one_sign(u):
        return True
    w = [comb(b+j-1,j) for j in range(len(u))]
    return one_sign([sum(x*y for x,y in zip(u[i:],w)) for i in range(len(u))])

def shapes(r,d):
    g = r-1
    return {(0,*mid,d) for mid in combinations(range(g,d-g+1),r-2)
            if all(y-x>=g for x,y in zip((0,*mid),(*mid,d)))}

class Budget(Exception): pass
def stop(*args): raise Budget
signal.signal(signal.SIGALRM,stop)
signal.setitimer(signal.ITIMER_REAL,220)
start = monotonic()
done, bad = Counter(), []
try:
    for r,d in [(3,26)]+[(4,d) for d in range(16,27)]:
        Js = shapes(r,d)
        neg = [(A,table(A//2,d,1) if A%2==0 else table(A,d,2))
               for A in range(-2*d-2,1)]
        @lru_cache(None)
        def pos(t): return table(t,d,1)
        for J in sorted(Js):
            rev = tuple(d-j for j in J[::-1])
            if J>rev: continue
            m = max(len(pol(pos(t),J)) for t in range(1,d+4))-1
            L = (m-1)*(d+2)+m*(d+1)-m*(m-1)
            fs = []
            for A,T in neg:
                step = 1 if A%2==0 else 2
                e = nullity(pol(T,J),m,step)
                if e: fs.append((step,A//2 if step==1 else A,e))
            B = L-sum(e for _,_,e in fs)
            assert B>=0
            vals = []
            for t in range(1,B+3):
                v = pol(pos(t),J)
                raw = res(v) if len(v)==m+1 else 0
                z,rem = divmod(raw,prod((s*t-b)**e for s,b,e in fs))
                assert rem==0
                vals.append(z)
            u = diag(vals)
            assert len(u)<=B+1
            if shift_ok(u,LIMIT+1-(B+2)):
                done[r,d]+=1
            else:
                bad.append((r,d,J))
            if rev!=J:
                w = diag(vals[::-1])
                # Backward from a=1 to a<=-d-LIMIT-1.
                if (shift_ok(w,d+2*B+10) or shift_ok(w,d+LIMIT+2)):
                    done[r,d]+=1
                else:
                    bad.append((r,d,rev))
        print("packets",r,"span",d,"unbounded-translate certificates",
              done[r,d],"of",len(Js),"seconds",round(monotonic()-start,1),flush=True)
        pos.cache_clear()
except Budget:
    print("time limit at",r,d,J,flush=True)
finally:
    signal.setitimer(signal.ITIMER_REAL,0)
    tmp.cleanup()
print("certified counts by (packet count,span)",dict(done),"uncertified among completed tests",bad,flush=True)
```
