```python
import hashlib
import math
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

import numpy as np

P = 2**61 - 1
N = 279_793_450
I = [0] + [pow(1 - 3**j, -1, P) for j in range(1, 27)]
H = [[] for _ in range(14)]
children = [[] for _ in range(14)]

def forests(rem, minimum=1, first=0):
    if not rem:
        yield ()
        return
    for s in range(minimum, rem + 1):
        if 0 < rem - s < s:
            continue
        for i in range(first if s == minimum else 0, len(H[s])):
            for tail in forests(rem - s, s, i):
                yield ((s, i),) + tail

# H_T = S_T - F_T; F_T = z times the product of the child H's.
for n in range(1, 14):
    for kids in forests(n - 1):
        a = [1]
        for s, i in kids:
            b = [0] * (len(a) + s)
            for k, x in enumerate(a):
                for j, y in enumerate(H[s][i]):
                    b[k + j] += x * y
            a = [x % P for x in b]
        S = sum(x * I[k + 1] for k, x in enumerate(a)) % P
        H[n].append((S,) + tuple(-x % P for x in a))
        children[n].append(kids)

assert list(map(len, H[1:])) == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486]

# Independent edge inclusion-exclusion checks for the star and the path.
star = sum((-1)**j * math.comb(25, j) * I[j + 1] * pow(I[1], 25 - j, P)
           for j in range(26)) % P
paths = [1]
for n in range(1, 27):
    paths.append(sum((-1)**(j - 1) * I[j] * paths[n - j]
                     for j in range(1, n + 1)) % P)
path_id = 0
for n in range(2, 14):
    path_id = children[n].index(((n - 1, path_id),))

native = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using U = std::uint64_t;
using W = __uint128_t;
constexpr U P = (U(1)<<61)-1;
constexpr int B = 64, K = 4096;
using Row = std::array<U,14>;
std::vector<Row> h[14];
U invs[27], starExpected, pathExpected, pathID, nu=0, nb=0;
bool checkedStar=false, checkedPath=false;
int lo,hi,ss[26],ii[26],used[B];
FILE *files[B];
U buf[B][K];
std::unordered_set<U> wanted;

U reduce(W x) {
    U t=(U(x)&P)+(U(x>>61)&P)+U(x>>122);
    t=(t&P)+(t>>61);
    return t>=P?t-P:t;
}
U dot(const U *a,const U *b,int n) {
    W x=0;
    for(int k=0;k<n;++k) x+=W(a[k])*b[k];
    return reduce(x);
}
void flush(int b) {
    if(std::fwrite(buf[b],sizeof(U),used[b],files[b])!=size_t(used[b]))
        throw std::runtime_error("bucket write failed");
    used[b]=0;
}
inline void emit(U x,char kind,int depth,int s,int i) {
    if(lo<0) {
        if(wanted.count(x)) {
            std::cout<<x<<' '<<kind;
            for(int k=0;k<depth;++k) std::cout<<' '<<ss[k]<<' '<<ii[k];
            std::cout<<' '<<s<<' '<<i<<'\n';
        }
    } else {
        int b=int(x>>55);
        if(b>=lo && b<hi) {
            buf[b][used[b]++]=x;
            if(used[b]==K) flush(b);
        }
    }
}
// a is the product of H over the already chosen centroid branches.
// Contract it with L before iterating over all possibilities for the last branch.
void uniqueTrees(int rem,int minimum,int first,const U *a,int depth) {
    int d=25-rem;
    if(rem<=12) {
        U w[14];
        for(int j=0;j<=rem;++j) w[j]=dot(a,invs+j+1,d+1);
        int start=(rem==minimum?first:0);
        const auto &last=h[rem];
        nu+=last.size()-start;
        if(depth==24 && rem==1) {
            if(dot(w,last[0].data(),2)!=starExpected) throw std::runtime_error("star check");
            checkedStar=true;
        }
        for(int i=start;i<int(last.size());++i)
            emit(dot(w,last[i].data(),rem+1),'U',depth,rem,i);
    }
    for(int s=minimum;s<=std::min(12,rem/2);++s) {
        int r=rem-s;
        if(r>12 && r<2*s) continue;
        for(int i=(s==minimum?first:0);i<int(h[s].size());++i) {
            W tmp[26]={};
            U next[26];
            for(int j=0;j<=s;++j)
                for(int k=0;k<=d;++k) tmp[j+k]+=W(h[s][i][j])*a[k];
            for(int k=0;k<=d+s;++k) next[k]=reduce(tmp[k]);
            ss[depth]=s; ii[depth]=i;
            uniqueTrees(r,s,i,next,depth+1);
        }
    }
}
int main(int argc,char **argv) {
    if(argc!=3) return 2;
    lo=std::stoi(argv[1]); hi=std::stoi(argv[2]);
    std::ifstream in("catalog",std::ios::binary);
    in.exceptions(std::ios::badbit|std::ios::failbit);
    auto read=[&](U *a,int n){in.read(reinterpret_cast<char*>(a),n*sizeof(U));};
    read(invs,27); read(&starExpected,1); read(&pathExpected,1); read(&pathID,1);
    for(int s=1;s<=13;++s) {
        U n; read(&n,1);
        h[s].resize(n);
        for(auto &row:h[s]) read(row.data(),s+1);
    }
    if(lo<0) {
        std::ifstream ties("ties");
        U x; while(ties>>x) wanted.insert(x);
        if(wanted.empty()) return 3;
    } else {
        for(int b=lo;b<hi;++b) {
            files[b]=std::fopen(("bucket"+std::to_string(b)).c_str(),"wb");
            if(!files[b]) throw std::runtime_error("bucket open failed");
        }
    }
    U one=1;
    uniqueTrees(25,1,0,&one,0);
    const auto &halves=h[13];
    for(int i=0;i<int(halves.size());++i) {
        const auto &a=halves[i];
        U w[14]; w[0]=a[0];
        // S_A*S_B - L(F_A*F_B), as a linear functional of H_B.
        for(int j=1;j<=13;++j) {
            U x=dot(a.data()+1,invs+j+1,13);
            w[j]=x?P-x:0;
        }
        if(U(i)==pathID) {
            if(dot(w,a.data(),14)!=pathExpected) throw std::runtime_error("path check");
            checkedPath=true;
        }
        ss[0]=13; ii[0]=i;
        nb+=halves.size()-i;
        for(int j=i;j<int(halves.size());++j)
            emit(dot(w,halves[j].data(),14),'B',1,13,j);
    }
    if(nu!=201837109 || nb!=77956341 || !checkedStar || !checkedPath)
        throw std::runtime_error("enumeration check");
    if(lo>=0) {
        for(int b=lo;b<hi;++b) {
            flush(b);
            if(std::fclose(files[b])) throw std::runtime_error("bucket close failed");
        }
        std::cout<<nu<<' '<<nb<<'\n';
    }
}
'''

@cache
def rooted(s, i):
    return tuple(sorted(rooted(t, j) for t, j in children[s][i]))

def parens(tree):
    return "(" + "".join(sorted(parens(t) for t in tree)) + ")"

# For a modular tie only: enumerate proper colorings with colors 0..325 by
# rooted DP. Pack weight coefficients in digits too wide for any carry.
WMAX = 325
BITS = 1 + 26 * (WMAX + 1).bit_length()
MASK = (1 << (BITS * (WMAX + 1))) - 1

@cache
def exact(tree):
    v = [1] * (WMAX + 1)
    for child in tree:
        total, by_color = exact(child)
        v = [(x * (total - y)) & MASK for x, y in zip(v, by_color)]
    v = tuple((x << (BITS * c)) & MASK for c, x in enumerate(v))
    return sum(v) & MASK, v

with tempfile.TemporaryDirectory(prefix="ps26-", dir=".") as name:
    work = Path(name).resolve()
    exe = work / "scan"
    compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not compiler:
        raise RuntimeError("No C++ compiler for the batched exact arithmetic kernel")
    subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=native, text=True, check=True)
    with (work / "catalog").open("wb") as f:
        np.asarray(I + [star, paths[26], path_id], dtype=np.uint64).tofile(f)
        for s in range(1, 14):
            np.asarray([len(H[s])], dtype=np.uint64).tofile(f)
            np.asarray(H[s], dtype=np.uint64).tofile(f)

    step = 64
    free = shutil.disk_usage(work).free
    while step > 1 and (N * 8 * step // 64) * 2 > free:
        step //= 2
    if free < 80_000_000:
        raise RuntimeError("Insufficient temporary disk space for even one residue bucket")
    digest = hashlib.sha256()
    extra = Counter()
    seen = 0
    for lo in range(0, 64, step):
        hi = lo + step
        counts = subprocess.check_output([str(exe), str(lo), str(hi)], cwd=work, text=True)
        assert tuple(map(int, counts.split())) == (201_837_109, 77_956_341)
        for b in range(lo, hi):
            file = work / f"bucket{b}"
            a = np.fromfile(file, dtype=np.uint64)
            file.unlink()
            a.sort()
            if len(a):
                assert int(a[0]) >> 55 == int(a[-1]) >> 55 == b
            seen += len(a)
            extra.update(map(int, a[1:][a[1:] == a[:-1]]))
            digest.update(a.astype("<u8", copy=False).data)
        print("sorted buckets through", hi - 1, "pooled trees", seen, flush=True)
    assert seen == N
    print("unique-centroid", 201_837_109, "bicentroid", 77_956_341,
          "distinct residues", seen - sum(extra.values()), "pairs", math.comb(seen, 2))
    print("sorted little-endian uint64 SHA-256", digest.hexdigest())
    print("star residue", star, "path residue", paths[26],
          "tied residue multiplicities", {x: m + 1 for x, m in extra.items()}, flush=True)

    if extra:
        (work / "ties").write_text("".join(f"{x}\n" for x in extra))
        rows = subprocess.check_output([str(exe), "-1", "-1"], cwd=work, text=True)
        groups = defaultdict(list)
        for row in rows.splitlines():
            val, kind, *ids = row.split()
            parts = [rooted(int(s), int(i)) for s, i in zip(ids[::2], ids[1::2])]
            if kind == "U":
                tree = tuple(sorted(parts))
                code = "U" + parens(tree)
            else:
                assert kind == "B" and len(parts) == 2
                left, right = parts
                tree = tuple(sorted(left + (right,)))
                code = "B" + "|".join(sorted(map(parens, parts)))
            groups[int(val)].append((code, exact(tree)[0]))
        assert set(groups) == set(extra)
        digit = (1 << BITS) - 1
        for val, group in groups.items():
            assert len(group) == len({code for code, _ in group}) == extra[val] + 1
            for i, (ca, a) in enumerate(group):
                for cb, b in group[:i]:
                    if a == b:
                        print("CERTIFIED EQUAL", val, ca, cb,
                              "common coefficients 0..325",
                              [(a >> (BITS * j)) & digit for j in range(326)])
                    else:
                        j = (((a ^ b) & -(a ^ b)).bit_length() - 1) // BITS
                        print("EXACT SPLIT", val, ca, cb, "weight", j,
                              "coefficients", (a >> (BITS * j)) & digit,
                              (b >> (BITS * j)) & digit)
```
