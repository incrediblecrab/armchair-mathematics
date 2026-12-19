```python
from pathlib import Path
from tempfile import TemporaryDirectory
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, prod
import hashlib
import shutil
import subprocess
import time
import numpy as np

M = 2**61 - 1
EXPECTED = 751_065_460
start_time = time.monotonic()

def moments(q):
    den = [(1 - pow(q, k, M)) % M for k in range(1, 28)]
    d = prod(den) % M
    assert d
    return d, [pow(v, -1, M) for v in den]

D3, L3 = moments(3)
assert D3 == 298246657270781163
print("D27(3) mod M:", D3, flush=True)

sizes, children = [], []
def forests(rem, lo, stop):
    if not rem:
        yield ()
        return
    for i in range(lo, bisect_right(sizes, rem, lo, stop)):
        for t in forests(rem-sizes[i], i, stop):
            yield (i,) + t

for s in range(1, 14):
    group = list(forests(s-1, 0, len(sizes)))
    children.extend(group)
    sizes.extend([s] * len(group))
assert len(set(children)) == len(children)
R = [0] + [sizes.count(s) for s in range(1, 14)]
f = [1] + [0]*26
N = [0]
for s in range(1, 14):
    assert f[s-1] == R[s]
    g = [sum(f[k-j*s]*comb(R[s]+j-1, j) for j in range(k//s+1))
         for k in range(27)]
    N.append(g[26] - f[26])
    f = g
assert sum(N) == EXPECTED
print("rooted counts:", R[1:], "centroid multiset counts:", N[1:],
      "total:", sum(N), flush=True)

def polys(t, factors):
    a = [1]
    for i in t:
        b = factors[i]
        c = [0]*(len(a)+len(b)-1)
        for j, x in enumerate(a):
            for k, y in enumerate(b):
                c[j+k] += x*y
        a = [x % M for x in c]
    return a

def catalog(L):
    factors = []
    for t in children:
        a = polys(t, factors)
        factors.append([sum(x*y for x,y in zip(a,L)) % M] + [-x % M for x in a])
    return factors

def value(t, factors, L):
    a = polys(t, factors)
    assert len(a) == 27
    return sum(x*y for x,y in zip(a,L)) % M

factors = catalog(L3)

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
using Poly=array<U,27>;
constexpr U M=(U(1)<<61)-1;
constexpr int B=128,K=32768;
vector<array<U,14>> fac;
int first[15], pathids[26], used[B];
U N[14],moment[27],counts[B],number;
FILE* files[B];
static U buf[B][K];
vector<U> wanted[14];
bool active[B];
ofstream samples,manifest,hits;

inline U red(W x) {
    U y=(U(x)&M)+(U(x>>61)&M)+U(x>>122);
    y=(y&M)+(y>>61);
    return y>=M ? y-M : y;
}
void flush(int b) {
    if(!used[b]) return;
    if(!files[b]) {
        string name="b"+to_string(b);
        files[b]=fopen(name.c_str(),"wb");
        if(!files[b]) throw runtime_error("cannot open bucket "+name);
    }
    if(fwrite(buf[b],sizeof(U),used[b],files[b])!=size_t(used[b]))
        throw runtime_error("bucket write failed");
    counts[b]+=used[b]; used[b]=0;
}
inline void put(U v) {
    int b=v>>54;
    buf[b][used[b]++]=v;
    if(used[b]==K) flush(b);
}
void record(ostream& out,int h,U ord,U v,int dep,int i) {
    out<<h<<' '<<ord<<' '<<v;
    for(int k=0;k<dep;++k) out<<' '<<pathids[k];
    out<<' '<<i<<'\n';
}
template<int H>
inline U dot(int i,const array<U,14>& w) {
    W x=0;
    for(int j=0;j<=H;++j) x+=W(fac[i][j])*w[j];
    return red(x);
}
template<int H,bool FIND>
void row(int lo,const Poly& a,int dep) {
    int begin=max(lo,first[H]),end=first[H+1];
    if(begin>=end) return;
    array<U,14> w;
    for(int j=0;j<=H;++j) {
        W x=0;
        for(int i=0;i<=26-H;++i) x+=W(a[i])*moment[i+j];
        w[j]=red(x);
    }
    for(int i=begin;i<end;++i) {
        U v=dot<H>(i,w);
        if constexpr(FIND) {
            if(active[v>>54] && binary_search(wanted[H].begin(),wanted[H].end(),v))
                record(hits,H,number+(i-begin),v,dep,i);
        } else put(v);
    }
    if constexpr(!FIND) {
        for(U k : {U(0),N[H]/2,N[H]-1}) {
            if(number<=k && k<number+U(end-begin)) {
                int i=begin+int(k-number);
                record(samples,H,k,dot<H>(i,w),dep,i);
            }
        }
    }
    number+=end-begin;
}
template<int H,bool FIND>
void walk(int rem,int lo,const Poly& a,int dep) {
    if(!rem) { row<H,FIND>(lo,a,dep); return; }
    int deg=26-H-rem;
    for(int s=1;s<=min(rem,H);++s) {
        if(rem!=s && rem-s<s) continue;
        for(int i=max(lo,first[s]);i<first[s+1];++i) {
            Poly c;
            for(int k=0;k<=deg+s;++k) {
                W v=0;
                for(int j=max(0,k-deg);j<=min(k,s);++j) v+=W(a[k-j])*fac[i][j];
                c[k]=red(v);
            }
            pathids[dep]=i;
            walk<H,FIND>(rem-s,i,c,dep+1);
        }
    }
}
template<bool FIND>
void run() {
    Poly one{}; one[0]=1;
    for(int h=1;h<=13;++h) {
        if constexpr(FIND) {
            if(wanted[h].empty()) continue;
            sort(wanted[h].begin(),wanted[h].end());
            fill(active,active+B,false);
            for(U v:wanted[h]) active[v>>54]=true;
        }
        number=0;
        #define CASE(H) case H: walk<H,FIND>(26-H,0,one,0); break;
        switch(h) { CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7)
                    CASE(8) CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) }
        assert(number==N[h]);
        if constexpr(!FIND) {
            for(int b=0;b<B;++b) { flush(b); manifest<<counts[b]<<' '; }
            manifest<<'\n';
        }
        cerr<<(FIND?"recovered profile ":"emitted profile ")<<h<<": "<<number<<'\n';
    }
}
int main(int argc,char**) {
    ifstream conf("conf");
    for(int h=1;h<=13;++h) {
        int r; conf>>r>>N[h]; first[h+1]=first[h]+r;
    }
    for(U& v:moment) conf>>v;
    assert(conf);
    fac.resize(first[14]);
    ifstream f("fac",ios::binary);
    static_assert(sizeof(fac[0])==14*sizeof(U));
    f.read(reinterpret_cast<char*>(fac.data()),fac.size()*sizeof(fac[0]));
    assert(f && f.peek()==EOF);
    if(argc==1) {
        samples.open("samples"); manifest.open("manifest");
        run<false>();
        for(FILE* p:files) if(p && fclose(p)) throw runtime_error("bucket close failed");
        samples.close(); manifest.close(); assert(samples && manifest);
    } else {
        ifstream w("wanted");
        int h; U v;
        while(w>>h>>v) { assert(h>=1 && h<=13 && v<M); wanted[h].push_back(v); }
        assert(w.eof());
        hits.open("hits"); run<true>(); hits.close(); assert(hits);
    }
}
'''

@lru_cache(None)
def rootcode(i):
    return "(" + "".join(sorted(rootcode(j) for j in children[i])) + ")"

def treecode(t):
    return "(" + "".join(sorted(rootcode(i) for i in t)) + ")"

def exact_series(t):
    # Base exceeds every coefficient: unrestricted weak compositions dominate.
    K = 351
    bits = comb(K+26,26).bit_length()+1
    mask = (1 << (bits*(K+1))) - 1
    @lru_cache(None)
    def fixed(cs):
        branches = [fixed(children[i]) for i in cs]
        vals = []
        for c in range(K+1):
            v = 1
            for total, roots in branches:
                v = (v*(total-roots[c])) & mask
            vals.append((v << (bits*c)) & mask)
        return sum(vals) & mask, vals
    v = fixed(tuple(t))[0]
    digit = (1 << bits)-1
    return [(v >> (bits*k)) & digit for k in range(K+1)]

with TemporaryDirectory(prefix="ps27-") as tmp:
    w = Path(tmp)
    free = shutil.disk_usage(w).free
    print("free scratch bytes:", free, flush=True)
    assert free >= 8*EXPECTED + 512_000_000
    a = np.zeros((len(factors),14), dtype=np.uint64)
    for i,b in enumerate(factors):
        a[i,:len(b)] = b
    a.tofile(w/"fac")
    (w/"conf").write_text("".join(f"{r} {n}\n" for r,n in zip(R[1:],N[1:])) +
                          " ".join(map(str,L3))+"\n")
    (w/"scan.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-march=native","-std=c++17","scan.cpp","-o","scan"],
                   cwd=w,check=True)
    subprocess.run(["./scan"],cwd=w,check=True)
    ends = np.loadtxt(w/"manifest",dtype=np.int64,ndmin=2)
    assert ends.shape == (13,128)
    assert ends.sum(axis=1).tolist() == np.cumsum(N[1:]).tolist()
    samples = (w/"samples").read_text().splitlines()
    assert len(samples) == 39
    for line in samples:
        h, ordinal, v, *t = map(int,line.split())
        assert sorted(t)==t and sum(sizes[i] for i in t)==26 and sizes[t[-1]]==h
        assert value(t,factors,L3)==v
    print("all residues emitted; 39 general-recurrence sample checks passed;",
          "elapsed seconds:",round(time.monotonic()-start_time,1),flush=True)

    digest = hashlib.sha256()
    ties = {}
    search = set()
    seen = 0
    for b,n in enumerate(ends[-1].tolist()):
        file = w/f"b{b}"
        assert file.stat().st_size == 8*n
        arr = np.fromfile(file,dtype=np.uint64)
        arr.sort()
        assert int(arr[0])>>54 == b == int(arr[-1])>>54
        digest.update(arr.astype("<u8",copy=False))
        dup = np.flatnonzero(arr[1:]==arr[:-1])
        if len(dup):
            reps = Counter(map(int,arr[dup]))
            del arr
            raw = np.fromfile(file,dtype=np.uint64)
            for v, adjacent in reps.items():
                pos = np.flatnonzero(raw==v)
                assert len(pos)==adjacent+1
                ties[v] = len(pos)
                for j in pos:
                    h = 1+int(np.searchsorted(ends[:,b],j,side="right"))
                    search.add((h,v))
            del raw
        else:
            del arr
        file.unlink()
        seen += n
        if b%16==15:
            print("sorted prefixes through",b,"residues",seen,"tied pairs so far",
                  sum(comb(k,2) for k in ties.values()),"elapsed seconds",
                  round(time.monotonic()-start_time,1),flush=True)
    assert seen == EXPECTED
    print("total",seen,"distinct at 3",seen-sum(k-1 for k in ties.values()),
          "tied unordered pairs",sum(comb(k,2) for k in ties.values()),
          "sorted little-endian uint64 SHA256",digest.hexdigest(),flush=True)
    if ties:
        (w/"wanted").write_text("".join(f"{h} {v}\n" for h,v in sorted(search)))
        subprocess.run(["./scan","find"],cwd=w,check=True)
        recovered = defaultdict(list)
        for line in (w/"hits").read_text().splitlines():
            h,ordinal,v,*t = map(int,line.split())
            assert value(t,factors,L3)==v and t==sorted(t)
            recovered[v].append(tuple(t))
        assert {v:len(ts) for v,ts in recovered.items()} == ties
        D9,L9 = moments(9)
        f9 = catalog(L9)
        print("D27(9) mod M:",D9,flush=True)
        survivors = 0
        for v,ts in recovered.items():
            assert len(set(ts))==len(ts)
            for t,u in combinations(ts,2):
                x,y = value(t,f9,L9),value(u,f9,L9)
                print("q3 tie:",v,"q9 residues:",x,y,"canonical trees:",
                      treecode(t),treecode(u),flush=True)
                if x!=y: continue
                survivors += 1
                delta = [a-b for a,b in zip(exact_series(t),exact_series(u))]
                for j in range(1,28):
                    for k in range(351,j-1,-1):
                        delta[k] -= delta[k-j]
                print("D27*(P_T-P_U) coefficients 0..351:",delta,
                      "exact equality:",not any(delta),flush=True)
        print("second-point surviving pairs:",survivors,flush=True)
```
