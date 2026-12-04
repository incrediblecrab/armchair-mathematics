```python
import hashlib
import math
import shutil
import subprocess
import tempfile
from functools import cache
from pathlib import Path

import numpy as np

p = (1 << 61) - 1
expected = (201837109, 77956341)
N = sum(expected)

def weights(q):
    den = [(1 - pow(q, k, p)) % p for k in range(1, 27)]
    D = math.prod(den) % p
    assert D != 0
    return [0] + [pow(x, -1, p) for x in den], D

h, D3 = weights(3)
h9, D9 = weights(9)
print("D26 mod p at 3 and 9:", D3, D9, flush=True)

def root_poly(children):
    f = [0, 1]
    for g in children:
        a = [0] * (len(f) + len(g) - 1)
        for i in range(1, len(f)):
            for j, b in enumerate(g):
                a[i+j] += f[i] * b
        f = [x % p for x in a]
    return f

def branch_factor(f, w):
    return [sum(x*y for x, y in zip(f, w)) % p] + [(-x) % p for x in f[1:]]

off = [0] * 15
sons, factors = [], []

def forests(rem, lower):
    if not rem:
        yield ()
        return
    for s in range(1, rem + 1):
        for i in range(max(lower, off[s]), off[s+1]):
            for rest in forests(rem-s, i):
                yield (i,) + rest

for n in range(1, 14):
    off[n] = len(sons)
    for children in forests(n-1, 0):
        sons.append(children)
        factors.append(branch_factor(root_poly(factors[i] for i in children), h))
    off[n+1] = len(sons)

r = [off[s+1]-off[s] for s in range(1, 14)]
assert r == [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486]
counts = [1] + [0]*25
for size, types in enumerate(r[:-1], 1):
    counts = [sum(counts[k-j*size]*math.comb(types+j-1, j)
                  for j in range(k//size+1)) for k in range(26)]
assert (counts[25], math.comb(r[-1]+1, 2)) == expected
print("Centroid census:", *expected, "total", N, flush=True)

# Independent edge-subset formulas for two probes in different centroid classes.
star = sum((-1)**k * math.comb(25, k) * pow(h[1], 25-k, p) * h[k+1]
           for k in range(26)) % p
paths = [1]
for n in range(1, 27):
    paths.append(sum((-1)**(k-1)*h[k]*paths[n-k] for k in range(1, n+1)) % p)
chain = 0
for s in range(2, 14):
    chain = sons.index((chain,), off[s], off[s+1])

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using U = uint64_t;
using W = __uint128_t;
constexpr U P=(U(1)<<61)-1;
constexpr int B=128, CAP=2048;
int lo,hi,shape[26],prefix[26];
uint32_t off[15];
U invs[27],count1=0,count2=0,star=0,path=0;
int chain;
std::vector<std::array<U,14>> g;
FILE* files[B]{};
U buf[B][CAP];
int used[B]{};
bool replay;
std::vector<U> wanted;

inline U red(W x){
    // Accumulating up to 26 products needs three base-2^61 limbs.
    U y=(U(x)&P)+(U(x>>61)&P)+U(x>>122);
    y=(y&P)+(y>>61);
    return y>=P ? y-P : y;
}
void flushbin(int b){
    if(used[b] && fwrite(buf[b],sizeof(U),used[b],files[b])!=size_t(used[b]))
        throw std::runtime_error("bucket write failed");
    used[b]=0;
}
inline void emit(U x,int pos,int id,bool halves){
    if(replay){
        if(std::binary_search(wanted.begin(),wanted.end(),x)){
            std::cout<<"MATCH "<<x<<" "<<(halves?'H':'C');
            for(int j=0;j<pos;j++) std::cout<<" "<<prefix[j];
            std::cout<<" "<<id<<"\n";
        }
    }else{
        int b=x>>54;
        if(b>=lo && b<hi){
            buf[b][used[b]++]=x;
            if(used[b]==CAP) flushbin(b);
        }
    }
    if(!halves && pos==24) star=x;
    if(halves && id==chain && prefix[0]==chain) path=x;
}
template<int S> void sweep(const U* w,int begin,int end,int pos,bool halves){
    for(int id=begin;id<end;id++){
        W acc=0;
        for(int j=0;j<=S;j++) acc+=W(w[j])*g[id][j];
        emit(red(acc),pos,id,halves);
    }
}
void finish(const U* f,int deg,int s,int first,int pos,bool halves){
    U w[14];
    for(int j=0;j<=s;j++){
        W acc=0;
        for(int i=1;i<=deg;i++) acc+=W(f[i])*invs[i+j];
        w[j]=red(acc);
    }
    int end=off[s+1];
    (halves?count2:count1)+=end-first;
    #define CASE(k) case k:sweep<k>(w,first,end,pos,halves);break
    switch(s){CASE(1);CASE(2);CASE(3);CASE(4);CASE(5);CASE(6);CASE(7);
              CASE(8);CASE(9);CASE(10);CASE(11);CASE(12);CASE(13);}
    #undef CASE
}
void trees(const U* f,int deg,int pos,int len){
    int s=shape[pos];
    int first=(pos && shape[pos-1]==s)?prefix[pos-1]:int(off[s]);
    if(pos+1==len){finish(f,deg,s,first,pos,false);return;}
    U a[27]; a[0]=0;
    for(int id=first;id<int(off[s+1]);id++){
        for(int k=1;k<=deg+s;k++){
            W acc=0;
            for(int j=std::max(0,k-deg);j<=std::min(s,k-1);j++)
                acc+=W(f[k-j])*g[id][j];
            a[k]=red(acc);
        }
        prefix[pos]=id;
        trees(a,deg+s,pos+1,len);
    }
}
void parts(int rem,int lower,int pos){
    if(!rem){const U z[2]={0,1};trees(z,1,0,pos);return;}
    for(int s=lower;s<=std::min(rem,12);s++){
        shape[pos]=s;parts(rem-s,s,pos+1);
    }
}
int main(int argc,char** argv){
    if(argc!=4) return 1;
    lo=std::atoi(argv[1]);hi=std::atoi(argv[2]);chain=std::atoi(argv[3]);
    replay=(lo<0);
    std::ifstream in("table",std::ios::binary);
    in.read((char*)off,sizeof(off));in.read((char*)invs,sizeof(invs));
    if(!in || off[14]>30000) return 2;
    g.resize(off[14]);in.read((char*)g.data(),g.size()*sizeof(g[0]));
    if(!in) return 3;
    if(replay){
        U x;while(std::cin>>x) wanted.push_back(x);
        std::sort(wanted.begin(),wanted.end());
    }else{
        for(int b=lo;b<hi;b++){
            char name[32];std::snprintf(name,sizeof(name),"bin%d",b);
            files[b]=fopen(name,"wb");if(!files[b]) return 4;
        }
    }
    parts(25,1,0);
    for(int i=off[13];i<int(off[14]);i++){
        U f[14]={};
        for(int j=1;j<=13;j++) f[j]=g[i][j]?P-g[i][j]:0;
        prefix[0]=i;finish(f,13,13,i,1,true);
    }
    if(!replay) for(int b=lo;b<hi;b++){
        flushbin(b);if(fclose(files[b])) return 5;
    }
    std::cout<<"CHECK "<<count1<<" "<<count2<<" "<<star<<" "<<path<<"\n";
}
'''

@cache
def code(i):
    return "(" + "".join(sorted(code(j) for j in sons[i])) + ")"

def tree_code(kind, ids):
    c = sorted(code(i) for i in ids)
    return "(" + "".join(c) + ")" if kind == "C" else "H" + "".join(c)

def evaluate(kind, ids, w):
    @cache
    def factor(i):
        return branch_factor(root_poly(factor(j) for j in sons[i]), w)
    if kind == "C":
        return branch_factor(root_poly(factor(i) for i in ids), w)[0]
    a, b = map(factor, ids)
    return (a[0]*b[0] - sum(a[i]*b[j]*w[i+j]
             for i in range(1, len(a)) for j in range(1, len(b)))) % p

with tempfile.TemporaryDirectory(prefix="ps26-", dir=".") as name:
    work = Path(name).resolve()
    exe = work / "enumerate"
    cxx = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if cxx is None:
        raise RuntimeError("No C++ compiler for the enumeration kernel")
    subprocess.run([cxx, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=src, text=True, check=True)
    table = np.zeros((len(factors), 14), dtype=np.uint64)
    for i, g in enumerate(factors):
        table[i, :len(g)] = g
    with (work / "table").open("wb") as out:
        np.array(off, dtype=np.uint32).tofile(out)
        np.array(h, dtype=np.uint64).tofile(out)
        table.tofile(out)

    def run(lo, hi, targets=""):
        proc = subprocess.run([str(exe), str(lo), str(hi), str(chain)], cwd=work,
                              input=targets, text=True, stdout=subprocess.PIPE, check=True)
        lines = proc.stdout.splitlines()
        assert lines.pop() == f"CHECK {expected[0]} {expected[1]} {star} {paths[26]}"
        return lines

    free = shutil.disk_usage(work).free
    span = min(128, (free - (256 << 20)) // (18 << 20))
    if span < 1:
        raise RuntimeError(f"Too little disk space for even one partition: {free} bytes free")
    digest = hashlib.sha256()
    ties = {}
    seen = 0
    for lo in range(0, 128, span):
        hi = min(128, lo+span)
        assert not run(lo, hi)
        for b in range(lo, hi):
            file = work / f"bin{b}"
            v = np.fromfile(file, dtype=np.uint64)
            file.unlink()
            v.sort()
            if len(v):
                assert int(v[0]) >> 54 == int(v[-1]) >> 54 == b
            seen += len(v)
            dup = v[1:][v[1:] == v[:-1]]
            if len(dup):
                keys, extra = np.unique(dup, return_counts=True)
                ties.update((int(k), int(c)+1) for k, c in zip(keys, extra))
            digest.update(memoryview(v.astype("<u8", copy=False)).cast("B"))
        print("Completed residue buckets", lo, "through", hi-1, "cumulative trees", seen,
              flush=True)
    assert seen == N
    print("Distinct residues:", N-sum(k-1 for k in ties.values()),
          "tied pairs:", sum(math.comb(k, 2) for k in ties.values()))
    print("SHA256(sorted little-endian uint64 residues):", digest.hexdigest(), flush=True)

    if ties:
        groups = {x: [] for x in ties}
        for line in run(-1, 0, "\n".join(map(str, ties))):
            tag, x, kind, *indices = line.split()
            x, ids = int(x), tuple(map(int, indices))
            assert tag == "MATCH" and evaluate(kind, ids, h) == x
            groups[x].append((tree_code(kind, ids), evaluate(kind, ids, h9)))
        from itertools import combinations
        for x, group in groups.items():
            assert len(group) == ties[x] == len(set(c for c, y in group))
            print("TIE AT 3", x, "codes and residues at 9:", group)
            for (a, y), (b, z) in combinations(group, 2):
                if y == z:
                    print("REQUIRES DEGREE-325 CERTIFICATE:", a, b, x, y)
```
