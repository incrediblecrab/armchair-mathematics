```python
import hashlib
import itertools
import math
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

import numpy as np

N = 104_636_890
P = 2**61 - 1
W = [0] + [pow(1 - 3**j, -1, P) for j in range(1, 26)]

size, children, H, word = [], [], [], []
groups = [[] for _ in range(13)]

def forests(rem, lo=0):
    if not rem:
        yield ()
        return
    for i in range(lo, len(size)):
        s = size[i]
        if s > rem:
            break
        if s == rem or 2*s <= rem:
            for tail in forests(rem-s, i):
                yield (i,) + tail

def encoding(ids):
    return "(" + "".join(sorted(word[i] for i in ids)) + ")"

for s in range(1, 13):
    for ids in forests(s-1):
        g = [1]
        for i in ids:
            a = [0] * (len(g) + size[i])
            for j, x in enumerate(g):
                for k, y in enumerate(H[i]):
                    a[j+k] += x*y
            g = [x % P for x in a]
        assert len(g) == s
        # F(z) = z*g(z); H(z) = L(F)-F(z), L(z^j) = W[j].
        S = sum(x*W[j+1] for j, x in enumerate(g)) % P
        groups[s].append(len(size))
        word.append(encoding(ids))
        size.append(s)
        children.append(ids)
        H.append((S,) + tuple(-x % P for x in g))

assert [len(g) for g in groups[1:]] == [1,1,2,4,9,20,48,115,286,719,1842,4766]
assert len(set(word)) == len(word)

# Independent enumeration counts, stratified by largest branch size.
ways = [1] + [0]*24
expected = []
lines = [" ".join(map(str, W[1:]))]
for s in range(1, 13):
    ids = groups[s]
    old = ways
    ways = [sum(old[j-s*k]*math.comb(len(ids)+k-1, k)
                for k in range(j//s+1)) for j in range(25)]
    expected.append(ways[24] - old[24])
    lines.append(str(len(ids)))
    lines.extend(" ".join(map(str, H[i])) for i in ids)
assert sum(expected) == N
table = ("\n".join(lines)+"\n").encode()

native = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using U = std::uint64_t;
using V = __uint128_t;
constexpr U P = (U(1)<<61)-1;
U w[26], counts[13], buf[64][2048];
int start[14], path[25], used[64], first, last;
bool replay;
std::FILE* files[64];
std::vector<std::array<U,13>> h;
std::unordered_set<U> wanted;

// Each accumulator sums at most 25 products < 2^122.
inline U reduce(V a) {
    U x = (U(a)&P) + (U(a>>61)&P) + U(a>>122);
    x = (x&P) + (x>>61);
    return x >= P ? x-P : x;
}
inline U dot(const U* a, const U* b, int n) {
    V v=0;
    for (int j=0;j<n;++j) v += V(a[j])*b[j];
    return reduce(v);
}
void flush(int b) {
    if (std::fwrite(buf[b],sizeof(U),used[b],files[b]) != std::size_t(used[b]))
        throw std::runtime_error("bucket write failed");
    used[b]=0;
}
void visit(int rem, int lo, int depth, const U* g) {
    int t=24-rem;
    if (rem<=12) {
        int begin=std::max(lo,start[rem]), end=start[rem+1];
        if (begin<end) {
            U weights[13];
            // L(z*g(z)*H_i(z)) is a dot product for every final branch i.
            for (int j=0;j<=rem;++j) weights[j]=dot(g,w+1+j,t+1);
            counts[rem] += end-begin;
            for (int i=begin;i<end;++i) {
                U v=dot(weights,h[i].data(),rem+1);
                int b=int(v>>55);
                if (b<first || b>=last) continue;
                if (replay) {
                    if (wanted.count(v)) {
                        std::cout << v;
                        for (int j=0;j<depth;++j) std::cout << ' ' << path[j];
                        std::cout << ' ' << i << '\n';
                    }
                } else {
                    buf[b][used[b]++]=v;
                    if (used[b]==2048) flush(b);
                }
            }
        }
    }
    for (int s=1;s<=std::min(12,rem/2);++s) {
        int left=rem-s;
        if (left>12 && left<2*s) continue;
        for (int i=std::max(lo,start[s]);i<start[s+1];++i) {
            U next[25];
            for (int k=0;k<=t+s;++k) {
                V v=0;
                for (int j=std::max(0,k-t);j<=std::min(k,s);++j)
                    v += V(g[k-j])*h[i][j];
                next[k]=reduce(v);
            }
            path[depth]=i;
            visit(left,i,depth+1,next);
        }
    }
}
int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    first=std::stoi(argv[1]); last=std::stoi(argv[2]); replay=(argc==4);
    for (int j=1;j<=25;++j) std::cin >> w[j];
    for (int s=1;s<=12;++s) {
        int n; std::cin >> n; start[s]=int(h.size());
        for (int i=0;i<n;++i) {
            std::array<U,13> a{};
            for (int j=0;j<=s;++j) std::cin >> a[j];
            h.push_back(a);
        }
    }
    start[13]=int(h.size());
    if (!std::cin) return 2;
    if (replay) {
        U v; while (std::cin >> v) wanted.insert(v);
    } else for (int b=first;b<last;++b) {
        files[b]=std::fopen(("bucket"+std::to_string(b)).c_str(),"wb");
        if (!files[b]) throw std::runtime_error("cannot open bucket");
    }
    U one=1; visit(24,0,0,&one);
    if (!replay) {
        for (int b=first;b<last;++b) {
            flush(b);
            if (std::fclose(files[b])) throw std::runtime_error("bucket close failed");
        }
        for (int s=1;s<=12;++s) std::cout << counts[s] << ' ';
    }
}
"""

# Independent inclusion-exclusion evaluations to check against the pooled output.
star = sum((-1)**j * math.comb(24,j) * pow(W[1],24-j,P) * W[j+1]
           for j in range(25)) % P
paths = [1]
for n in range(1,26):
    paths.append(sum((-1)**(j-1)*W[j]*paths[n-j] for j in range(1,n+1)) % P)

extra, hits = Counter(), defaultdict(list)
digest = hashlib.sha256()
read = 0
with tempfile.TemporaryDirectory(prefix="ps25-", dir=".") as directory:
    tmp = Path(directory).resolve()
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cc:
        raise RuntimeError("No C++ compiler for the inner modular dot-product loop")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-o","scan","-"],
                   cwd=tmp, input=native.encode(), check=True)

    def scan(first, last, targets=()):
        args = ["./scan",str(first),str(last)]
        data = table
        if targets:
            args.append("replay")
            data += (" ".join(map(str,targets))+"\n").encode()
        return subprocess.run(args,cwd=tmp,input=data,stdout=subprocess.PIPE,
                              check=True).stdout

    # Limit temporary storage on a shared filesystem; each pass still visits every profile.
    batch = min(64, (shutil.disk_usage(tmp).free//2)//(16*1024**2))
    if not batch:
        raise RuntimeError("Insufficient temporary disk space for one prefix bucket")
    for first in range(0,64,batch):
        last = min(first+batch,64)
        assert list(map(int,scan(first,last).split())) == expected
        for b in range(first,last):
            file = tmp / f"bucket{b}"
            assert file.stat().st_size % 8 == 0
            a = np.fromfile(file,dtype=np.uint64)
            file.unlink()
            a.sort()
            if len(a):
                assert int(a[0]) >> 55 == int(a[-1]) >> 55 == b
            for v in (star,paths[25]):
                if v >> 55 == b:
                    k = int(a.searchsorted(np.uint64(v)))
                    assert k < len(a) and int(a[k]) == v
            extra.update(map(int,a[1:][a[1:] == a[:-1]]))
            digest.update(a.astype("<u8",copy=False).data)
            read += len(a)
            del a
    assert read == N
    if extra:
        for line in scan(0,64,extra).splitlines():
            v,*ids = map(int,line.split())
            assert ids == sorted(ids) and sum(size[i] for i in ids) == 24
            hits[v].append(tuple(ids))
        assert set(hits) == set(extra)
        for v, trees in hits.items():
            assert len(set(map(encoding,trees))) == len(trees) == extra[v]+1

tie_pairs = sum(m*(m+1)//2 for m in extra.values())
print("order=25 trees=",read,"distinct residues=",read-sum(extra.values()),
      "unordered pairs=",math.comb(read,2),"modular tie pairs=",tie_pairs)
print("counts by largest branch size 1..12:",expected)
print("star residue:",star,"path residue:",paths[25])
print("SHA-256, globally sorted little-endian uint64:",digest.hexdigest())

# For a tie, count edge subsets by their component sizes. The component
# containing the subtree root stays open until its parent edge is processed.
@cache
def inventory(ids):
    states = {(1,()):1}
    for i in ids:
        nxt = Counter()
        for (u,a),m in states.items():
            for (v,b),k in inventory(children[i]).items():
                closed = tuple(sorted(a+b))
                nxt[u+v,closed] += m*k
                nxt[u,tuple(sorted(closed+(v,)))] += m*k
        states = nxt
    return states

D = [1]
for j in range(1,26):
    D = [a-b for a,b in zip(D+[0]*j,[0]*j+D)]

@cache
def quotient(part):
    a = D.copy()
    for j in part:
        for k in range(j,len(a)):
            a[k] += a[k-j]
        assert not any(a[-j:])
        del a[-j:]
    assert len(a) == 301
    return a

def numerator(ids, residue):
    parts = Counter()
    for (v,b),count in inventory(ids).items():
        parts[tuple(sorted(b+(v,)))] += count
    assert sum(parts.values()) == 2**24
    f = [0]*301
    for part,count in parts.items():
        signed = (-1)**(25-len(part))*count
        for j,c in enumerate(quotient(part)):
            f[j] += signed*c
    def at3(poly):
        return sum(c*pow(3,j,P) for j,c in enumerate(poly)) % P
    assert at3(f) == residue*at3(D) % P
    return f

equal = 0
for v, trees in sorted(hits.items()):
    polys = [numerator(t,v) for t in trees]
    for i,j in itertools.combinations(range(len(trees)),2):
        a,b = polys[i],polys[j]
        difference = next((k for k in range(301) if a[k] != b[k]),None)
        print("tie residue and distinct centroid-rooted parenthesis encodings:",
              v,encoding(trees[i]),encoding(trees[j]))
        if difference is None:
            equal += 1
            print("COUNTEREXAMPLE: common D_25*S coefficients, ascending:",a)
        else:
            print("first differing numerator coefficient:",difference,a[difference],b[difference])
print("exactly equal nonisomorphic pairs:",equal)
if not equal:
    print("Order 25 separates globally; with the supplied earlier results the lower bound is 26.")
```
