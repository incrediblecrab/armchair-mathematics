```python
import ctypes as ct
import itertools as it
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter
from functools import cache

import numpy as np

started = time.monotonic()
p = 2**61 - 1
v = [0] + [pow(1 - 2**j, -1, p) for j in range(1, 28)]
expected = 751_065_460
resume_index = 0

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for s in range(lo, min(n, 13) + 1):
        if n == s or n >= 2*s:
            for tail in partitions(n-s, s):
                yield (s,) + tail

def runs(part):
    return [(s, sum(1 for _ in group)) for s, group in it.groupby(part)]

def conv(a, h):
    c = [0] * (len(a) + len(h) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(h):
            c[i+j] += x*y
    return [x % p for x in c]

# Each entry is (leaves, pendant two-vertex branches, parenthesis code, H).
# For an attached rooted tree, b counts exactly the occurrences of a subtree
# of size two. A degree-two centroid at order 27 has two size-13 children,
# so it cannot contribute an additional leaf to b.
roots = [[] for _ in range(14)]
for s in range(1, 14):
    for part in partitions(s-1):
        groups = runs(part)
        pools = [it.combinations_with_replacement(roots[d], k) for d, k in groups]
        for choice in it.product(*pools):
            a, code, leaves, twigs = [1], 1, int(s == 1), int(s == 2)
            for (d, _), same_size in zip(groups, choice):
                for ell, b, child_code, h in same_size:
                    code = (code << (2*d)) | child_code
                    leaves += ell
                    twigs += b
                    a = conv(a, h)
            f = sum(x*y for x, y in zip(a, v[1:])) % p
            roots[s].append((leaves, twigs, code << 1, (f,) + tuple(-x % p for x in a)))
    roots[s].sort()
    assert len({r[2] for r in roots[s]}) == len(roots[s])

sizes = list(map(len, roots))
assert sizes[1:] == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486]

def multiplicity(part):
    return math.prod(math.comb(sizes[s]+k-1, k) for s, k in runs(part))

parts = list(partitions(26))
census = sum(map(multiplicity, parts))
prefix_count = sum(multiplicity(part[:-1]) for part in parts)
assert census == expected
print("Centroid multiset census:", census, "prefixes before last branch:", prefix_count, flush=True)

# Independently count the (ell,b) classes by the multiset generating function.
types = Counter((s, ell, b) for s in range(1,14) for ell,b,_,_ in roots[s])
dp = [Counter() for _ in range(27)]
dp[0][0,0] = 1
for (s, ell, b), t in types.items():
    for m in range(26, s-1, -1):
        for k in range(1, m//s+1):
            c = math.comb(t+k-1, k)
            for (i,j), x in dp[m-k*s].items():
                dp[m][i+k*ell,j+k*b] += c*x
classes = sorted(dp[26].items())
assert sum(n for _, n in classes) == census
print("Nonempty classes:", len(classes), "largest:", max(classes, key=lambda x:x[1]), flush=True)

# This kernel uses a prefix forest A and a final branch B. It precomputes
# w_j = L(z^(j+1) A(z)), so each tree costs just one dot product w.H_B.
src = r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using U = uint64_t;
using W = __uint128_t;
constexpr U P = (U(1)<<61)-1;
inline U red(W x) {
    U t = (U(x)&P) + (U(x>>61)&P) + U(x>>122);
    t = (t&P) + (t>>61);
    return t >= P ? t-P : t;
}
struct Root { U h[14], code; int l,b; };
struct Group { int l,b,lo,hi; };
struct Plan { U w[14],code; int cut; };
std::vector<Root> r[14];
std::vector<Group> groups[14];
std::vector<Plan> plans[14][27][27];
U invs[28], counts[28][28], nplans;

void forest(int smax,int rem,int last,int first,int used,int l,int b,U code,const U* a) {
    if (!rem) {
        Plan row{};
        row.code=code;
        row.cut=(last==smax ? first : 0);
        for(int j=0;j<=smax;++j) {
            W z=0;
            for(int i=0;i<=used;++i) z+=W(a[i])*invs[i+j+1];
            row.w[j]=red(z);
        }
        plans[smax][l][b].push_back(row);
        ++nplans;
        for(const auto& g:groups[smax])
            counts[l+g.l][b+g.b]+=std::max(0,g.hi-std::max(g.lo,row.cut));
        return;
    }
    for(int s=last;s<=std::min(rem,smax);++s) {
        if(rem!=s && rem<2*s) continue;
        for(int k=(s==last?first:0);k<int(r[s].size());++k) {
            const Root& h=r[s][k];
            U y[27];
            for(int t=0;t<=used+s;++t) {
                W z=0;
                for(int j=std::max(0,t-used);j<=std::min(s,t);++j)
                    z+=W(a[t-j])*h.h[j];
                y[t]=red(z);
            }
            forest(smax,rem-s,s,k,used+s,l+h.l,b+h.b,(code<<(2*s))|h.code,y);
        }
    }
}
extern "C" U prepare(const U* rows,int n,const U* v,U* out) {
    std::copy(v,v+28,invs);
    for(int i=0;i<n;++i,rows+=18) {
        int s=rows[0],l=rows[1],b=rows[2],idx=r[s].size();
        Root x{}; x.l=l; x.b=b; x.code=rows[3];
        std::copy(rows+4,rows+18,x.h);
        r[s].push_back(x);
        auto& g=groups[s];
        if(g.empty() || g.back().l!=l || g.back().b!=b) g.push_back({l,b,idx,idx});
        ++g.back().hi;
    }
    U one=1;
    for(int s=1;s<=13;++s) {
        forest(s,26-s,1,0,0,0,0,0,&one);
        for(auto& a:plans[s]) for(auto& b:a) b.shrink_to_fit();
    }
    for(int i=0;i<28;++i) for(int j=0;j<28;++j) out[28*i+j]=counts[i][j];
    return nplans;
}
template<int S,int Mode>
void scan(int l,int b,U mask,U key,U* out,U cap,U& n) {
    for(const auto& g:groups[S]) {
        int i=l-g.l,j=b-g.b;
        if(i<0 || j<0) continue;
        for(const auto& a:plans[S][i][j]) {
            for(int k=std::max(g.lo,a.cut);k<g.hi;++k) {
                const auto& h=r[S][k];
                W z=0;
                for(int d=0;d<=S;++d) z+=W(a.w[d])*h.h[d];
                U f=red(z);
                if constexpr(Mode!=0) if((f&mask)!=key) continue;
                if(n<cap) {
                    if constexpr(Mode==2)
                        out[n]=((((U(1)<<(2*(26-S)))|a.code)<<(2*S))|h.code)<<1;
                    else out[n]=f;
                }
                ++n;
            }
        }
    }
    if constexpr(S<13) scan<S+1,Mode>(l,b,mask,key,out,cap,n);
}
extern "C" U collect(int l,int b,U mask,U key,int codes,U* out,U cap) {
    U n=0;
    if(codes) scan<1,2>(l,b,mask,key,out,cap,n);
    else if(mask) scan<1,1>(l,b,mask,key,out,cap,n);
    else scan<1,0>(l,b,0,0,out,cap,n);
    return n;
}
"""

def decode(code):
    stack = []
    for bit in bin(code)[2:]:
        if bit == "1":
            stack.append([])
        else:
            t = tuple(stack.pop())
            if stack:
                stack[-1].append(t)
    assert not stack
    return t

# Independent exact certificate for a modular tie: signed edge-subset counts
# indexed by (open root component size, closed component size partition).
@cache
def forest_table(t):
    table = Counter({(1, ()): 1})
    for child in t:
        nxt = Counter()
        for (i,a), x in table.items():
            for (j,b), y in forest_table(child).items():
                nxt[i, tuple(sorted(a+b+(j,)))] += x*y
                nxt[i+j, tuple(sorted(a+b))] -= x*y
        table = nxt
    return table

D = [1]
for j in range(1,28):
    D = [x-y for x,y in zip(D+[0]*j, [0]*j+D)]
D2 = math.prod(1-2**j for j in range(1,28)) % p

def numerator(code, residue):
    parts = Counter()
    for (i,a), x in forest_table(decode(code)).items():
        parts[tuple(sorted(a+(i,)))] += x
    ans = [0]*352
    for part, x in parts.items():
        assert sum(part) == 27
        h = D[:]
        for k in part:
            for i in range(k,len(h)):
                h[i] += h[i-k]
            assert not any(h[-k:])
            del h[-k:]
        for i,y in enumerate(h):
            ans[i] += x*y
    assert sum(x << i for i,x in enumerate(ans)) % p == residue*D2 % p
    return tuple(ans)

cc = next((shutil.which(c) for c in ("c++","g++","clang++") if shutil.which(c)), None)
if cc is None:
    print("Census complete; native modular scan not run: no C++ compiler.", flush=True)
else:
    with tempfile.TemporaryDirectory(prefix="tree27-") as tmp:
        so = os.path.join(tmp, "kernel.so")
        link = "-dynamiclib" if sys.platform == "darwin" else "-shared"
        subprocess.run([cc,"-O3","-std=c++17","-fPIC",link,"-x","c++","-","-o",so],
                       input=src, text=True, check=True, timeout=60)
        lib = ct.CDLL(so)
        U = ct.c_uint64
        ptr = ct.POINTER(U)
        def dataptr(a):
            return a.ctypes.data_as(ptr)
        lib.prepare.argtypes = [ptr,ct.c_int,ptr,ptr]
        lib.prepare.restype = U
        lib.collect.argtypes = [ct.c_int,ct.c_int,U,U,ct.c_int,ptr,U]
        lib.collect.restype = U
        rows = np.zeros((sum(sizes),18), dtype=np.uint64)
        i = 0
        for s in range(1,14):
            for l,b,code,h in roots[s]:
                rows[i,:4] = s,l,b,code
                rows[i,4:4+len(h)] = h
                i += 1
        counts = np.zeros((28,28), dtype=np.uint64)
        inv = np.array(v,dtype=np.uint64)
        assert lib.prepare(dataptr(rows),len(rows),dataptr(inv),dataptr(counts)) == prefix_count
        assert {(i,j):int(counts[i,j]) for i,j in zip(*counts.nonzero())} == dict(classes)

        # Independent inclusion-exclusion evaluations for the path and star.
        path = [1]
        for n in range(1,28):
            path.append(sum((-1)**(j-1)*v[j]*path[n-j] for j in range(1,n+1)) % p)
        star = sum((-1)**k*math.comb(26,k)*v[k+1]*v[1]**(26-k) for k in range(27)) % p
        one = np.empty(1,dtype=np.uint64)
        for (l,b),f in [((2,2),path[27]),((26,0),star)]:
            assert lib.collect(l,b,0,0,0,dataptr(one),1) == 1 and int(one[0]) == f
        print("Independent path/star residues:", path[27], star, flush=True)

        limit = 16_000_000
        def check_shard(l,b,N,mask,key,hits):
            a = np.empty(min(N,limit),dtype=np.uint64)
            n = lib.collect(l,b,mask,key,0,dataptr(a),len(a))
            if n > len(a):
                del a
                assert mask < p
                return (check_shard(l,b,N,2*mask+1,key,hits) +
                        check_shard(l,b,N,2*mask+1,key+mask+1,hits))
            a = a[:n]
            a.sort()
            for i in range(1,n,1<<20):
                end = min(i+(1<<20),n)
                x = a[i:end]
                hits.update(map(int,x[x == a[i-1:end-1]]))
            return n

        checked = tied_pairs = equal_pairs = 0
        last_print = time.monotonic()
        for idx, ((l,b),N) in enumerate(classes):
            if idx < resume_index:
                continue
            if time.monotonic()-started > 248:
                print("TIME CHECKPOINT: next resume_index =",idx,
                      "checked this run =",checked,"tied pairs =",tied_pairs,
                      "equal polynomials =",equal_pairs,flush=True)
                break
            shards = 1
            if N > limit:
                while 9*limit*shards < 10*N:
                    shards *= 2
            hits = Counter()
            assert sum(check_shard(l,b,N,shards-1,key,hits) for key in range(shards)) == N
            for f,extra in hits.items():
                a = np.empty(extra+1,dtype=np.uint64)
                assert lib.collect(l,b,p,f,1,dataptr(a),len(a)) == len(a)
                codes = list(map(int,a))
                assert len(set(codes)) == len(codes)
                polys = {c:numerator(c,f) for c in codes}
                for c,d in it.combinations(codes,2):
                    tied_pairs += 1
                    if polys[c] == polys[d]:
                        equal_pairs += 1
                        print("CERTIFIED COUNTEREXAMPLE:",(l,b),bin(c),bin(d),
                              "D27*F ascending coefficients:",polys[c],flush=True)
                    else:
                        k = next(i for i,(x,y) in enumerate(zip(polys[c],polys[d])) if x!=y)
                        print("Separated modular tie:",(l,b),f,bin(c),bin(d),
                              "first numerator difference:",k,polys[c][k],polys[d][k],flush=True)
            checked += N
            if time.monotonic()-last_print > 20:
                print("Through class",idx,(l,b),"checked",checked,"tied pairs",tied_pairs,flush=True)
                last_print = time.monotonic()
        else:
            assert checked == sum(n for _,n in classes[resume_index:])
            print("COMPLETE indices",resume_index,"through",len(classes)-1,
                  "trees checked",checked,"modular tied pairs",tied_pairs,
                  "identical-polynomial pairs",equal_pairs,flush=True)
```
