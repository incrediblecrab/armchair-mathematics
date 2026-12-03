```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory

N = 8257
primes = [p for p in range(2, N + 1)
          if all(p % d for d in range(2, isqrt(p) + 1))]
groups = defaultdict(list)
fallback = []
active = []
coverage = Counter()
for n in range(8193, 8257):
    if primes[bisect_right(primes, n + 1) - 1] >= n - 2:
        coverage["prime-bound rows"] += 1
        continue
    active.append(n)
    for a in range((n - 5)//2 + 1):
        coverage["anchors"] += 1
        hi = bisect_right(primes, n - a)
        lo = max(bisect_right(primes, n//2), hi - 6)
        for p in reversed(primes[lo:hi]):
            r = n - p
            if min(r + 1, 2*(r - a + 1)) >= 5:
                groups[n, p].append(a)
                coverage["searched prime branches"] += 1
            else:
                coverage["Vandermonde-only branches"] += 1
            if a + p > n - a:
                break
        else:
            if hi - lo < 6:
                fallback.append((n, a))

# Five- and six-site modular positive controls; independently brute-forced below.
controls = {(n, 7): list(range((n - 5)//2 + 1)) for n in (11, 12, 13)}
jobs = {**controls, **groups}
data = "".join(f"{n} {p} {len(A)} " + " ".join(map(str, A)) + "\n"
               for (n, p), A in sorted(jobs.items()))

cpp = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using V = array<int,4>;
struct Triple { uint64_t key; int i,j,k; };
V add(V x, const V& y, int p) {
    for (int h=0;h<4;++h) {
        x[h]+=y[h];
        if (x[h]>=p) x[h]-=p;
    }
    return x;
}
uint64_t pack(const V& x) {
    uint64_t z=0;
    for (int v:x) z=(z<<14)|uint64_t(v);
    return z;
}
int main() {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int n,p,count;
    while(cin>>n>>p>>count) {
        vector<int> anchors(count);
        for(int& a:anchors) cin>>a;
        int m=anchors.front(), r=n-p, w=r-m+1;
        assert(2*p>n && p<(1<<14) && m<=r && r<p);
        vector<int> K, C(w), inv(w+1);
        C[0]=1; inv[1]=1;
        for(int i=1;i<w;++i) {
            if(i>1) inv[i]=p-(p/i)*inv[p%i]%p;
            C[i]=(C[i-1]*(r-i+1)%p)*inv[i]%p;
        }
        for(int k=m;k<=r;++k) K.push_back(k);
        for(int k=p;k<=n-m;++k) K.push_back(k);
        int L=K.size();
        vector<V> pos(L),neg(L);
        for(int i=0;i<L;++i) {
            int k=K[i], v=C[k<p ? r-k : k-p];
            if(k&1) v=p-v;
            for(int j=0;j<4;++j) {
                pos[i][j]=v; neg[i][j]=v?p-v:0;
                v=v*(k%p)%p;
            }
        }
        vector<Triple> T;
        for(int i=1;i<L;++i) for(int j=i+1;j<L;++j) {
            if(K[j]-K[i]==p) continue;
            V u=add(pos[i],pos[j],p);
            for(int k=j+1;k<L;++k) {
                if(K[k]-K[i]==p || K[k]-K[j]==p) continue;
                T.push_back({pack(add(u,pos[k],p)),i,j,k});
            }
        }
        sort(T.begin(),T.end(),[](const Triple& x,const Triple& y){return x.key<y.key;});
        for(int a:anchors) {
            int ia=a-m, high=n-a, partner=a+p;
            auto match=[&](uint64_t key,int j,int h) {
                int last=h<0?j:h;
                auto it=lower_bound(T.begin(),T.end(),key,
                    [](const Triple& x,uint64_t y){return x.key<y;});
                for(;it!=T.end() && it->key==key;++it) {
                    if(it->i<=last || K[it->k]>high) continue;
                    if(K[it->i]==partner || K[it->j]==partner || K[it->k]==partner) continue;
                    cout<<n<<' '<<p<<' '<<a<<' '<<K[j]<<' ';
                    if(h>=0) cout<<K[h]<<' ';
                    cout<<K[it->i]<<' '<<K[it->j]<<' '<<K[it->k]<<'\n';
                }
            };
            for(int j=ia+1;j+3<L && K[j]<=high;++j) {
                if(K[j]==partner) continue;
                V u=add(neg[ia],neg[j],p);
                match(pack(u),j,-1);
                for(int h=j+1;h+3<L && K[h]<=high;++h) {
                    if(K[h]==partner || K[h]-K[j]==p) continue;
                    match(pack(add(u,neg[h],p)),j,h);
                }
            }
        }
    }
}
"""
with TemporaryDirectory() as tmp:
    src, exe = Path(tmp)/"search.cpp", Path(tmp)/"search"
    src.write_text(cpp)
    run([which("c++") or which("g++"), "-std=c++17", "-O3", str(src), "-o", str(exe)],
        check=True)
    lines = run([str(exe)], input=data, text=True, capture_output=True,
                check=True).stdout.splitlines()

@lru_cache(maxsize=1)
def signed_row(n):
    half = [1]
    for k in range(n//2):
        half.append(half[-1]*(n-k)//(k+1))
    return [(-1 if k & 1 else 1)*half[min(k, n-k)] for k in range(n+1)]

def moments(row, sites, depth=4):
    return tuple(sum(row[k]*k**j for k in sites) for j in range(depth))

control_seen = set()
counts = Counter()
five_unique, six_unique, hits = set(), set(), set()
for line in lines:
    n, p, *sites = map(int, line.split())
    sites = tuple(sites)
    row = signed_row(n)
    M = moments(row, sites)
    assert all(x % p == 0 for x in M)
    if n < 8193:
        item = (n, p, sites)
        assert item not in control_seen
        control_seen.add(item)
        continue
    if len(sites) == 5:
        counts["five visible modular matches"] += 1
        five_unique.add((n, sites))
        if M[0] == 0:
            counts["five with zero partial M0"] += 1
            continue
        b, rem = divmod(M[1], M[0])
        if rem:
            continue
        counts["five with integral missing weight"] += 1
        if not n-p < b < p:
            continue
        counts["five with missing weight in invisible interval"] += 1
        sites = tuple(sorted((*sites, b)))
        M = moments(row, sites)
    else:
        counts["six visible modular matches"] += 1
        six_unique.add((n, sites))
    counts["completed supports checked (with multiplicity)"] += 1
    if not any(M):
        hits.add((n, sites))

oracle = set()
for (n, p), anchors in controls.items():
    row = signed_row(n)
    for a in anchors:
        V = [k for k in range(a+1, n-a+1) if row[k] % p and k != a+p]
        for s in (5,6):
            for rest in combinations(V, s-1):
                sites = (a, *rest)
                if all(x % p == 0 for x in moments(row, sites)):
                    oracle.add((n, p, sites))
assert oracle == control_seen and {len(x[2]) for x in oracle} == {5,6}

def whole_interval(n, a, stats):
    row = signed_row(n)
    R = range(a+1, n-a+1)
    pairs = defaultdict(list)
    for i, j in combinations(R, 2):
        pairs[-row[a]-row[i]-row[j]].append((i,j))
    for k, l, m in combinations(R, 3):
        for i, j in pairs.get(row[k]+row[l]+row[m], ()):
            if j < k:
                stats["fallback exact M0 matches"] += 1
                sites = (a,i,j,k,l,m)
                if not any(moments(row, sites)):
                    yield (n, sites)

assert list(whole_interval(5, 0, Counter())) == [(5, (0,1,2,3,4,5))]
for n,a in fallback:
    hits.update(whole_interval(n,a,counts))

print("Coverage:", dict(coverage), "searched (n,p) groups:", len(groups))
print("Independent small-grid modular control matches:", len(oracle))
print("Whole-interval fallback:", len(fallback), "anchors,",
      sum(comb(n-2*a,5) for n,a in fallback), "anchored six-subsets")
print("Counts:", dict(counts))
print("Unique (n,visible support) counts:", len(five_unique), len(six_unique))
print("Completed target range 8193..8256 inclusive; exact hits:", len(hits))
for n, sites in sorted(hits):
    print("HIT n,support,M0..M5:", n, sites, moments(signed_row(n), sites, 6))
```
