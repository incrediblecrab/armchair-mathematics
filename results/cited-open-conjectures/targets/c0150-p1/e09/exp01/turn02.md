```python
import hashlib
import itertools
import os
import shutil
import subprocess
import tempfile
from functools import cache
from math import comb
from pathlib import Path

import numpy as np

p = (1 << 61) - 1
inv = [0] + [pow(1 - (1 << j), -1, p) for j in range(1, 27)]
expected = dict(enumerate([
    4, 330, 8853, 110999, 784687, 3476671, 10367386, 21896180,
    34058553, 40201911, 36844603, 26668886, 15442832, 7221068,
    2745275, 851922, 216334, 44931, 7643, 1059, 121, 11, 1
], 3))

sizes, leaves, costs, children, messages = [], [], [], [], []

def forests(w, first=0):
    if not w:
        yield ()
        return
    for i in range(first, len(sizes)):
        if sizes[i] > w:
            break
        for tail in forests(w - sizes[i], i):
            yield (i,) + tail

def message(hs, geometric, reduce):
    a = [1]
    for h in hs:
        b = [0] * (len(a) + len(h) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(h):
                b[i + j] += x * y
        a = list(map(reduce, b))
    f = reduce(sum(x * geometric[j + 1] for j, x in enumerate(a)))
    return [f] + [reduce(-x) for x in a]

for s in range(1, 13):
    rows = []
    for ch in forests(s - 1):
        l = sum(leaves[i] for i in ch) if ch else 1
        c = (1, 0, 2)[min(2, sum(costs[i] for i in ch))]
        rows.append((l, c, ch))
    for l, c, ch in sorted(rows):
        h = message((messages[i] for i in ch), inv, lambda x: x % p)
        sizes.append(s)
        leaves.append(l)
        costs.append(c)
        children.append(ch)
        messages.append(h)

assert len(sizes) == 7813
catalog = (str(len(sizes)) + "\n" + " ".join(map(str, inv[1:])) + "\n" +
           "\n".join(" ".join(map(str, (s, l, c, *h)))
                     for s, l, c, h in zip(sizes, leaves, costs, messages)) + "\n").encode()

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U P = (U(1)<<61)-1;
struct Type { U h[13]; int s,l,c; };
std::vector<Type> t;
std::vector<std::array<unsigned,26>> feasible;
int lo[13][26], hi[13][26], path[26], goal;
bool finding;
U wanted;
std::FILE* files[16];
U buffer[16][4096];
unsigned used[16];

template<int S> U dot(const U* w,const U* h) {
    Wide a=0;
    for(int j=0;j<=S;++j) a+=Wide(w[j])*h[j];
    U v=(U(a)&P)+(U(a>>61)&P)+U(a>>122);
    v=(v&P)+(v>>61);
    return v>=P?v-P:v;
}
using Dot=U(*)(const U*,const U*);
constexpr Dot dots[]={nullptr,dot<1>,dot<2>,dot<3>,dot<4>,dot<5>,dot<6>,
                      dot<7>,dot<8>,dot<9>,dot<10>,dot<11>,dot<12>};

void flush(int k) {
    if(std::fwrite(buffer[k],sizeof(U),used[k],files[k])!=used[k]) std::exit(3);
    used[k]=0;
}
void visit(int rem,int first,int need,int cost,int depth,const U* w) {
    if(rem<=12) {
        const auto f=dots[rem];
        for(int i=std::max(first,lo[rem][need]);i<hi[rem][need];++i) {
            if(cost+t[i].c==1) continue;
            U v=f(w,t[i].h);
            if(finding) {
                if(v==wanted) {
                    for(int j=0;j<depth;++j) std::cout<<path[j]<<' ';
                    std::cout<<i<<'\n';
                }
            } else {
                int k=int(v>>57);
                buffer[k][used[k]++]=v;
                if(used[k]==4096) flush(k);
            }
        }
    }
    for(int i=first;i<int(t.size()) && 2*t[i].s<=rem;++i) {
        int r=rem-t[i].s, l=need-t[i].l;
        if(l<1 || !(feasible[i][r] & (1u<<l))) continue;
        // w[k] = L(z^(1+k) times the product of messages already chosen).
        U next[26];
        auto f=dots[t[i].s];
        for(int j=0;j<=r;++j) next[j]=f(w+j,t[i].h);
        path[depth]=i;
        visit(r,i,l,std::min(2,cost+t[i].c),depth+1,next);
    }
}
int main(int argc,char** argv) {
    std::ios::sync_with_stdio(false);
    goal=std::atoi(argv[1]); finding=(argc==3);
    if(finding) wanted=std::stoull(argv[2]);
    int n; std::cin>>n;
    U w[26]; for(U& v:w) std::cin>>v;
    t.resize(n);
    for(int i=0;i<n;++i) {
        auto& a=t[i]; std::cin>>a.s>>a.l>>a.c;
        for(int j=0;j<=a.s;++j) std::cin>>a.h[j];
        if(!hi[a.s][a.l]) lo[a.s][a.l]=i;
        hi[a.s][a.l]=i+1;
    }
    if(!std::cin) return 2;
    feasible.resize(n+1); feasible[n][0]=1;
    for(int i=n-1;i>=0;--i) {
        feasible[i]=feasible[i+1];
        for(int r=t[i].s;r<=25;++r)
            feasible[i][r]|=feasible[i][r-t[i].s]<<t[i].l;
    }
    if(!finding) for(int k=0;k<16;++k) {
        files[k]=std::fopen(("bucket"+std::to_string(k)).c_str(),"wb");
        if(!files[k]) return 3;
    }
    visit(25,0,goal,0,0,w);
    if(!finding) for(int k=0;k<16;++k) {
        flush(k); if(std::fclose(files[k])) return 3;
    }
}
'''

@cache
def branch_code(i):
    return "(" + "".join(branch_code(j) for j in children[i]) + ")"

def exact_numerator(ch):
    # Recover all 326 coefficients as signed base-B digits. The absolute
    # coefficient bound follows by ignoring properness, then multiplying by D.
    bits, digits = 192, 326
    B = 1 << bits
    assert 2 * (1 << 26) * comb(350, 25) < B
    mask = (1 << (bits * digits)) - 1
    geom = [0] + [sum(1 << (bits*k) for k in range(0, digits, j))
                  for j in range(1, 27)]
    @cache
    def h(i):
        return message((h(j) for j in children[i]), geom, lambda x: x & mask)
    v = message((h(i) for i in ch), geom, lambda x: x & mask)[0]
    for j in range(1, 27):
        v = (v - (v << (bits*j))) & mask
    out = []
    for _ in range(digits):
        a = v & (B-1)
        if a >= B//2:
            a -= B
        out.append(a)
        v = (v-a) >> bits
    return out

# Independent edge-subset calculation for the complete three-leaf batch:
# retain t_i consecutive edges of arm i at the hub, leaving a free path.
path_f = [1]
for n in range(1, 13):
    path_f.append(sum((-1)**(j-1)*inv[j]*path_f[n-j]
                      for j in range(1, n+1)) % p)
def spider(arms):
    terms = itertools.product(*(range(a+1) for a in arms))
    total = 0
    for ts in terms:
        x = (-1)**sum(ts) * inv[1+sum(ts)]
        for a, t in zip(arms, ts):
            x *= path_f[a-t]
        total += x
    return total % p
three = {spider(a) for a in itertools.combinations_with_replacement(range(1,13,2),3)
         if sum(a)==25}
star = sum((-1)**j * comb(25,j) * pow(inv[1],25-j,p) * inv[j+1]
           for j in range(26)) % p
assert len(three) == 4

compiler = next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d, "enumerate").resolve())
    subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src.encode(), check=True)
    total = distinct = tie_pairs = equal_pairs = 0
    fingerprint = hashlib.sha256()
    for l, count in expected.items():
        subprocess.run([exe, str(l)], cwd=d, input=catalog, check=True)
        n = repeats = 0
        ties, small = set(), set()
        digest = hashlib.sha256()
        for k in range(16):
            file = Path(d, "bucket"+str(k))
            a = np.fromfile(file, dtype=np.uint64)
            file.unlink()
            a.sort()
            if a.size:
                assert int(a[0]) >> 57 == int(a[-1]) >> 57 == k
            eq = np.flatnonzero(a[1:] == a[:-1])
            ties.update(map(int, a[eq]))
            repeats += eq.size
            n += a.size
            digest.update(a.astype("<u8", copy=False))
            if l in (3,25):
                small.update(map(int,a))
        assert n == count, (l,n,count)
        if l == 3: assert small == three
        if l == 25: assert small == {star}
        total += n
        distinct += n-repeats
        fingerprint.update(digest.digest())
        print("leaves",l,"trees",n,"distinct residues",n-repeats,
              "sorted SHA256",digest.hexdigest(),flush=True)
        if small:
            print("  independently checked residues:",sorted(small),flush=True)
        recovered_repeats = 0
        for v in sorted(ties):
            result = subprocess.run([exe,str(l),str(v)], cwd=d, input=catalog,
                                    stdout=subprocess.PIPE, check=True)
            codes = [tuple(map(int,line.split())) for line in result.stdout.splitlines()]
            assert len(codes) >= 2 and len(set(codes)) == len(codes)
            recovered_repeats += len(codes)-1
            polys = [exact_numerator(ch) for ch in codes]
            for i,j in itertools.combinations(range(len(codes)),2):
                tie_pairs += 1
                pair = ["("+"".join(map(branch_code,codes[k]))+")" for k in (i,j)]
                gap = next((k for k in range(326) if polys[i][k]!=polys[j][k]),None)
                if gap is None:
                    equal_pairs += 1
                    print("COUNTEREXAMPLE:",pair,"D26*F ascending coefficients:",polys[i],
                          flush=True)
                else:
                    print("modular tie:",pair,"residue",v,"first numerator difference",
                          gap,polys[i][gap],polys[j][gap],flush=True)
        assert recovered_repeats == repeats
    assert total == 200950260
    print("FINAL trees, distinct (leaves,residue), tied pairs, equal-polynomial pairs:",
          total,distinct,tie_pairs,equal_pairs)
    print("SHA256 of concatenated binary leaf-batch digests:", fingerprint.hexdigest())
```
