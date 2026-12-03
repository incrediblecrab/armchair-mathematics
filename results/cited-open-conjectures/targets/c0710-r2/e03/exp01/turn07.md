```python
from itertools import combinations
from collections import Counter
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Enumerate all translated 13-supports that survive the span-17 and
# four-term-AP bans, not just models returned in a particular SAT order.
src = r"""
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
using U = uint64_t;
U win[57][15], ap[57][19];
int x[13];
long long total;
std::map<std::vector<int>,std::pair<U,int>> families;
U bit(int i) { return U(1)<<i; }
void visit(int i, U m) {
    if(i==13) {
        ++total;
        std::vector<int> c;
        for(int e : x) for(int d=1; 18*d<=e; ++d) {
            if(!(m & bit(e-18*d))) continue;
            U z = m & win[e][d];
            if(__builtin_popcountll(z)!=3) continue;
            int k=0, r=0, g=18;
            while(z) {
                int h=(e-__builtin_ctzll(z))/d;
                k |= 1<<(h-1); r |= 1<<(17-h);
                int a=g, b=h;
                while(b) { int t=a%b; a=b; b=t; }
                g=a; z &= z-1;
            }
            if(g==1) c.push_back(std::min(k,r));
        }
        std::sort(c.begin(), c.end());
        c.erase(std::unique(c.begin(),c.end()),c.end());
        auto &v=families[c];
        if(!v.second) v.first=m;
        ++v.second;
        return;
    }
    int left=12-i, hi=56-18*(left/4)-(left%4);
    int lo=x[i-1]+1;
    if(i>=4) lo=std::max(lo,x[i-4]+18);
    for(int e=lo; e<=hi; ++e) {
        bool ok=true;
        for(int d=1; 3*d<=e && ok; ++d)
            if((m & ap[e][d])==ap[e][d]) ok=false;
        for(int d=1; 4*d<=e && ok; ++d)
            if(__builtin_popcountll(m & win[e][d])>=4) ok=false;
        if(ok) { x[i]=e; visit(i+1,m|bit(e)); }
    }
}
int main() {
    for(int e=0;e<57;++e) {
        for(int d=1; d<=14; ++d)
            for(int j=1; j<=17 && j*d<=e; ++j) win[e][d]|=bit(e-j*d);
        for(int d=1;3*d<=e;++d)
            ap[e][d]=bit(e-d)|bit(e-2*d)|bit(e-3*d);
    }
    x[0]=0; visit(1,1);
    std::printf("%lld %zu\n",total,families.size());
    for(auto const &p:families) {
        std::printf("%llu %d",(unsigned long long)p.second.first,p.second.second);
        for(int k:p.first) std::printf(" %d",k);
        std::puts("");
    }
}
"""
def pattern(k):
    t = (0, *(h for h in range(1,18) if k & (1<<(h-1))), 18)
    return min(t, tuple(18-x for x in reversed(t)))

def short(S):
    out = set()
    for t in combinations(S,5):
        g = gcd(*(j-t[0] for j in t))
        u = tuple((j-t[0])//g for j in t)
        if u[-1] <= 18:
            out.add(min(u, tuple(u[-1]-j for j in reversed(u))))
    return out

with TemporaryDirectory() as td:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cc:
        raise RuntimeError("No native compiler available for exhaustive enumeration")
    p = Path(td)/"enumerate.cpp"
    exe = Path(td)/"enumerate"
    p.write_text(src)
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(p),"-o",str(exe)],
                   check=True)
    data = subprocess.check_output([str(exe)], timeout=215).splitlines()

total, nf = map(int,data[0].split())
F = {}
hist = Counter()
for row in data[1:]:
    m,n,*edge = map(int,row.split())
    E = frozenset(edge)
    F[E] = (m,n)
    hist[len(E)] += n
assert len(F)==nf and sum(hist.values())==total
print("Translated supports, distinct short-class families:",total,nf)
print("Histogram (# distinct short classes : # supports):",sorted(hist.items()))

# A pairwise-disjoint family of class lists gives a certified lower
# bound on how many span-18 classes a successful classification needs,
# even granting complete lists for EVERY smaller class.
freq = Counter(k for E in F for k in E)
used = set()
packing = []
for E in sorted(F, key=lambda e:(len(e),sum(freq[k] for k in e),sorted(e))):
    if not used.isdisjoint(E):
        continue
    used.update(E)
    m,n = F[E]
    S = tuple(i for i in range(57) if (m>>i)&1)
    assert len(S)==13 and short(S)=={pattern(k) for k in E}
    assert all(not all(a+j*d in S for j in range(4))
               for d in range(1,19) for a in range(57-3*d))
    packing.append((S,sorted(pattern(k) for k in E)))
print("Certified lower bound on required span-18 classes:",len(packing))
print("Witness supports for disjoint lists:",[s for s,e in packing])
print("First three lists:",packing[:3])
```
