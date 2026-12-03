```python
import itertools
import shutil
import subprocess
import tempfile
from pathlib import Path
from fractions import Fraction
from functools import reduce
from math import gcd, lcm

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

# Recover the seven-vertex template from its reported certificate size.
# Extend all six-vertex classes; the added vertex may be required to have
# maximal (outdegree, indegree), since every class has such a vertex.
source = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using U = std::uint64_t;
using G = std::array<int,7>;
int pc(int x) { return __builtin_popcount((unsigned)x); }
G unpack(U k, int n) {
    G a{}; for(int i=0;i<n;++i) a[i]=(k>>(7*i))&127; return a;
}
U canonical(const G& a, const G& c, int n) {
    G p{}; for(int i=0;i<n;++i) p[i]=i;
    std::sort(p.begin(),p.begin()+n,[&](int i,int j){
        return c[i]!=c[j] ? c[i]<c[j] : i<j;
    });
    U best=~U(0);
    auto visit=[&](auto&& self,int s)->void {
        if(s==n) {
            U k=0;
            for(int i=0;i<n;++i) for(int j=0;j<n;++j)
                k|=U((a[p[i]]>>p[j])&1)<<(7*i+j);
            best=std::min(best,k); return;
        }
        int e=s+1; while(e<n && c[p[e]]==c[p[s]]) ++e;
        do { self(self,e); } while(std::next_permutation(p.begin()+s,p.begin()+e));
    };
    visit(visit,0); return best;
}
void columns(const G& a,G& pos,G& neg) {
    for(int i=0;i<7;++i) {
        int b=0;
        for(int j=0;j<7;++j) if(a[i]&(1<<j)) b|=a[j];
        b&=~(a[i]|(1<<i));
        for(int j=0;j<7;++j) {
            if(a[i]&(1<<j)) pos[j]|=1<<i;
            if(b&(1<<j)) neg[j]|=1<<i;
        }
    }
}
bool strong(const G& a) {
    G t=a;
    for(int i=0;i<7;++i) t[i]|=1<<i;
    for(int j=0;j<7;++j) for(int i=0;i<7;++i)
        if(t[i]&(1<<j)) t[i]|=t[j];
    return std::all_of(t.begin(),t.end(),[](int v){return v==127;});
}
U binary[128][128][2];
constexpr int limit=78125, words=(limit+63)/64; // 5^7
U bounded[2187][words];
bool hasBinary(const G& a) {
    G pos{},neg{}; columns(a,pos,neg);
    U l=~U(0), h=~U(0);
    for(int j=0;j<7;++j) {
        l&=binary[pos[j]][neg[j]][0]; h&=binary[pos[j]][neg[j]][1];
    }
    return l||h;
}
void prepareBounded() {
    std::vector<int> vals(limit);
    for(int c=0;c<2187;++c) {
        vals[0]=0; int t=c,len=1;
        for(int i=0;i<7;++i) {
            int w=t%3; t/=3; if(w==2) w=-1;
            for(int d=1;d<=4;++d) for(int k=0;k<len;++k)
                vals[d*len+k]=vals[k]+d*w;
            len*=5;
        }
        for(int k=1;k<limit;++k) if(vals[k]<=0)
            bounded[c][k/64]|=U(1)<<(k%64);
    }
}
bool hasBounded(const G& a) {
    G pos{},neg{},c{}; columns(a,pos,neg);
    for(int j=0;j<7;++j) for(int i=6;i>=0;--i)
        c[j]=3*c[j]+((pos[j]>>i)&1)+2*((neg[j]>>i)&1);
    for(int k=0;k<words;++k) {
        U b=~U(0); for(int j=0;j<7;++j) b&=bounded[c[j]][k];
        if(b) return true;
    }
    return false;
}
int main() {
    for(int p=0;p<128;++p) for(int q=0;q<128;++q) for(int s=1;s<128;++s)
        if(pc(p&s)<=pc(q&s)) binary[p][q][s/64]|=U(1)<<(s%64);
    std::unordered_set<U> base{0};
    for(int n=1;n<=7;++n) {
        std::unordered_set<U> next;
        int k=n-1,lim=1; for(int i=0;i<k;++i) lim*=3;
        std::vector<int> outs(lim),ins(lim);
        for(int d=0;d<lim;++d) {
            int t=d;
            for(int i=0;i<k;++i,t/=3) {
                if(t%3==1) outs[d]|=1<<i;
                if(t%3==2) ins[d]|=1<<i;
            }
        }
        for(U key:base) {
            G g=unpack(key,k), old{};
            for(int i=0;i<k;++i) {
                old[i]=8*pc(g[i]);
                for(int j=0;j<k;++j) old[i]+=(g[j]>>i)&1;
            }
            for(int d=0;d<lim;++d) {
                G c{}; c[k]=8*pc(outs[d])+pc(ins[d]);
                bool ok=true;
                for(int i=0;i<k;++i) {
                    c[i]=old[i]+8*((ins[d]>>i)&1)+((outs[d]>>i)&1);
                    if(c[i]>c[k]) {ok=false; break;}
                }
                if(!ok) continue;
                G a=g; a[k]=outs[d];
                for(int i=0;i<k;++i) if(ins[d]&(1<<i)) a[i]|=1<<k;
                if(n==7 && (hasBinary(a)||!strong(a))) continue;
                next.insert(canonical(a,c,n));
            }
        }
        base.swap(next);
        std::cerr<<n<<" "<<base.size()<<"\n";
    }
    prepareBounded();
    for(U k:base) if(!hasBounded(unpack(k,7))) std::cout<<k<<"\n";
}
"""
with tempfile.TemporaryDirectory() as td:
    src, exe = Path(td)/"enumerate.cpp", Path(td)/"enumerate"
    src.write_text(source)
    subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3",
                    str(src), "-o", str(exe)], check=True)
    run = subprocess.run([str(exe)], text=True, capture_output=True, check=True)
print("All classes up to six; strong nonbinary at seven:\n" + run.stderr)
keys = sorted(map(int, run.stdout.split()))
print("No certificate with maximum <= 4:", keys)
assert len(keys) == 8

def residual(a):
    s = (a @ a > 0) & (a == 0) & ~np.eye(len(a), dtype=bool)
    return a - s.astype(int)

def pooled_system(a):
    n = len(a)
    k = n*(n-1)
    b = np.zeros((k+n,k), dtype=int)
    m = residual(a)
    for z in range(n):
        keep = [i for i in range(n) if i != z]
        t = slice(z*(n-1),(z+1)*(n-1))
        b[t,t] = residual(a[np.ix_(keep,keep)]).T
        b[k:,t] = m[keep,:].T
    return b

def integerize(x, test):
    for bound in (100,10000,1000000,100000000):
        fs = [Fraction(float(t)).limit_denominator(bound) for t in x]
        den = lcm(*(f.denominator for f in fs))
        v = [int(f*den) for f in fs]
        g = reduce(gcd, v, 0)
        if g:
            v = np.array([a//g for a in v], dtype=object)
            if min(v)>=0 and test(v):
                return v
    raise ArithmeticError("could not reconstruct exact witness")

for key in keys:
    a = np.array([[(key>>(7*i+j))&1 for j in range(7)] for i in range(7)])
    m = residual(a)
    # Minimize t with M^T y <= 0, sum(y) >= 1, 0 <= y_i <= t.
    lhs = np.vstack((np.c_[m.T,np.zeros(7)],
                     np.r_[-np.ones(7),0],
                     np.c_[np.eye(7),-np.ones(7)]))
    opt = milp(np.r_[np.zeros(7),1], integrality=np.ones(8),
               bounds=Bounds(0,np.inf),
               constraints=LinearConstraint(lhs,-np.inf,np.r_[np.zeros(7),-1,np.zeros(7)]))
    assert opt.success, opt.message
    y = np.rint(opt.x[:7]).astype(int)
    assert min(y)>=0 and sum(y)>0 and max(y@m)<=0
    b = pooled_system(a)
    h,k = b.shape
    p = linprog(np.zeros(k), A_ub=b,b_ub=np.zeros(h),
                A_eq=np.ones((1,k)),b_eq=[1],bounds=(0,None),method="highs")
    print("key",key,"standalone",y.tolist(),"pooled",p.message)
    if p.success:
        x = integerize(p.x,lambda x: sum(x)>0 and max(b@x)<=0)
        if max(y)>=10:
            print("arcs",np.argwhere(a).tolist(),"standalone residual",(y@m).tolist())
            print("deletion rows (z omitted)",x.reshape(7,6).tolist())
            print("pool residual",(b@x)[-7:].tolist())
    else:
        assert p.status==2
        d = linprog(np.ones(h),A_ub=-b.T,b_ub=-np.ones(k),bounds=(0,None),method="highs")
        assert d.success
        q = integerize(d.x,lambda q:min(b.T@q)>0)
        print("arcs",np.argwhere(a).tolist(),"standalone residual",(y@m).tolist())
        print("dual deletion rows",q[:-7].reshape(7,6).tolist(),"restored",q[-7:].tolist())
        print("B^T q",(b.T@q).reshape(7,6).tolist())
```
