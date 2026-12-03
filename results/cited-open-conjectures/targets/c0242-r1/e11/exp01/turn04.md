```python
import ctypes as ct
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path
from time import monotonic

import numpy as np
from sympy import primerange

cpp = r"""
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
using U = uint64_t;
using I = uint32_t;
struct Entry { U key; I mask; };
constexpr U one = 0x0001000100010001ULL;
constexpr U high = 0x8000800080008000ULL;
static inline U add(U x, U y, U p) {
    U t=x+y;
    return t-(((((t|high)-one*p)&high)>>15)*p);
}
static inline U hashkey(U x) {
    x=(x^(x>>29))*0x9e3779b97f4a7c15ULL;
    return x^(x>>32);
}
static std::vector<Entry> words(const U* col,int off,int n,int p,bool neg) {
    std::vector<Entry> w(I(1)<<n);
    w[0]={0,0};
    for(int j=0;j<n;++j) {
        I h=I(1)<<j;
        U k=col[off+j];
        if(neg) k=add(one*p-k,0,p);
        for(I i=0;i<h;++i) w[h+i]={add(w[i].key,k,p),h+i};
    }
    return w;
}
static std::vector<I> buckets(std::vector<Entry>& w,int p,bool split) {
    if(!split) return {0,I(w.size())};
    std::vector<I> begin(p+1);
    for(auto e:w) ++begin[1+(e.key&65535)];
    for(int j=1;j<=p;++j) begin[j]+=begin[j-1];
    auto pos=begin;
    std::vector<Entry> sorted(w.size());
    for(auto e:w) sorted[pos[e.key&65535]++]=e;
    w.swap(sorted);
    return begin;
}
extern "C" size_t join4(const U* col,int n,int p,U target,int split,U** out) {
    int h=n/2, g=n-h;
    int a=split?std::max(0,h-std::min(18,(h+8)/2)):0;
    int c=split?std::max(0,g-std::min(18,(g+8)/2)):0;
    auto A=words(col,0,a,p,false), B=words(col,a,h-a,p,false);
    auto C=words(col,h,c,p,true), D=words(col,h+c,g-c,p,true);
    for(auto &e:C) e.key=add(e.key,target,p);
    auto bi=buckets(B,p,split), di=buckets(D,p,split);
    auto complement=[&](int u,U k) {
        if(!split) return 0;
        int b=u-int(k&65535);
        return b<0?b+p:b;
    };
    std::vector<U> keys,ans;
    std::vector<I> masks;
    for(int u=0;u<(split?p:1);++u) {
        size_t count=0;
        for(auto e:A) {
            int b=complement(u,e.key);
            count+=bi[b+1]-bi[b];
        }
        if(!count) continue;
        size_t cap=2;
        while(cap<count+count/2+1) cap*=2;
        keys.assign(cap,~U(0));
        masks.resize(cap);
        for(auto e:A) {
            int b=complement(u,e.key);
            for(I j=bi[b];j<bi[b+1];++j) {
                U k=add(e.key,B[j].key,p);
                size_t s=hashkey(k)&(cap-1);
                while(keys[s]!=~U(0)) s=(s+1)&(cap-1);
                keys[s]=k;
                masks[s]=e.mask|(B[j].mask<<a);
            }
        }
        for(auto e:C) {
            int b=complement(u,e.key);
            for(I j=di[b];j<di[b+1];++j) {
                U k=add(e.key,D[j].key,p);
                size_t s=hashkey(k)&(cap-1);
                while(keys[s]!=~U(0)) {
                    if(keys[s]==k)
                        ans.push_back(U(masks[s])|(U(e.mask|(D[j].mask<<c))<<h));
                    s=(s+1)&(cap-1);
                }
            }
        }
    }
    *out=nullptr;
    if(!ans.empty()) {
        *out=static_cast<U*>(std::malloc(ans.size()*sizeof(U)));
        if(!*out) std::abort();
        std::memcpy(*out,ans.data(),ans.size()*sizeof(U));
    }
    return ans.size();
}
extern "C" void release(U* p) {std::free(p);}
"""

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def interval(a, b):
    return ((1 << (b-a+1))-1) << a

def pack(v):
    return sum(int(x) << (16*j) for j, x in enumerate(v))

def run(lib):
    U = ct.c_uint64
    ptr = ct.POINTER(U)
    lib.join4.argtypes = [ptr, ct.c_int, ct.c_int, U, ct.c_int, ct.POINTER(ptr)]
    lib.join4.restype = ct.c_size_t
    lib.release.argtypes = [ptr]
    lib.release.restype = None

    def solve(w, p, target, split):
        out = ptr()
        size = lib.join4(w, len(w), p, pack(target), split, ct.byref(out))
        masks = out[:size] if size else []
        lib.release(out)
        return masks

    test = np.array([[0,0,0,0], [4,2,6,3], [4,2,6,3], [6,6,6,6],
                     [2,3,4,0], [1,6,3,2], [5,4,3,2], [0,0,0,0]])
    tw = (U*len(test))(*(pack(v) for v in test))
    target = (test[1]+test[3]) % 7
    want = [m for m in range(1 << len(test))
            if np.array_equal(test[list(bits(m))].sum(axis=0) % 7, target)]
    for split in (0,1):
        assert sorted(solve(tw,7,target,split)) == want

    start = monotonic()
    for n in (8254,8255):
        m = n-3
        N = n if n%2 else n-1
        q = Fraction(3136,N-3136+1)
        B = q/(1-q*q) + 2*q*(1+q*q)/((N-6272)*(1-q*q)**2)
        assert B < 1

        # Compute the actual signed integer binomial row once, independently
        # of the sparse-support formula used to schedule primes.
        exact = [1]
        for i in range(m):
            numerator = -exact[-1]*(m-i)
            v, r = divmod(numerator, i+1)
            assert r == 0
            exact.append(v)
        assert sum(exact) == 0 and exact[-1] == (-1)**m

        parent = list(range(n+1))
        def root(i):
            while parent[i] != i:
                i = parent[i]
            return i
        for order, d in ((8252,2063),(8254,4127)):
            assert order >= m
            for s in range(n-order+1):
                for i in range(s+d,s+order+1,d):
                    x,y = sorted((root(s),root(i)))
                    parent[y] = x
        aliases = [(i,root(i)) for i in range(n+1) if root(i) != i]

        def collapse(x):
            for i,j in aliases:
                if x & (1 << i):
                    x = (x ^ (1 << i)) | (1 << j)
            return x
        def uncollapse(x):
            return x | sum(1 << i for i,j in aliases if x & (1 << j))
        def support(p):
            a,r = divmod(m,p)
            assert a in (1,2) and r+3 < p
            return collapse(sum(interval(j*p,j*p+r+3) for j in range(a+1)))

        goal = collapse(interval(3137,N-3137))
        used = 1
        states = [0]
        closures = []
        initial = list(reversed(list(primerange(8147,m+1)))) + [4111]
        pool = {int(p):support(int(p)) for p in primerange(3001,8147)
                if p != 4111 and m//p in (1,2) and m%p+3 < p}
        print("starting",n,"B =",B,flush=True)
        while states and (initial or pool):
            if initial:
                p = int(initial.pop(0))
                supp = support(p)
            else:
                p = min(pool,key=lambda p:((pool[p] & ~used).bit_count(),-p))
                supp = pool.pop(p)
            ks = list(bits(supp & ~used))
            f = len(ks)
            assert f <= 62, (n,p,f)

            row = np.fromiter((c % p for c in exact),dtype=np.int32,count=m+1)
            C = np.zeros((n+1,4),dtype=np.int32)
            for s in range(4):
                C[s:s+m+1,s] = row
            for i,j in aliases:
                C[j] += C[i]
                C[i] = 0
            C %= p
            actual = int.from_bytes(np.packbits(C.any(axis=1),bitorder="little").tobytes(),"little")
            assert not (actual & ~supp)
            cols = (U*f)(*(pack(C[k]) for k in ks))
            old = used & supp
            cache = {}
            live = []
            for z in states:
                ix = list(bits(z & old))
                target = tuple((-C[ix].sum(axis=0,dtype=np.int64)) % p)
                if target not in cache:
                    exts = []
                    for mask in solve(cols,p,target,int(f>=35)):
                        chosen = [ks[i] for i in bits(mask)]
                        assert np.array_equal(C[chosen].sum(axis=0,dtype=np.int64) % p,target)
                        exts.append(sum(1 << k for k in chosen))
                    cache[target] = exts
                live.extend(z | e for e in cache[target])
            assert len(live) == len(set(live))
            if p in (8243,8237,8233,8147,4111,3989,7963,3889,7759,7757,
                     6917,6911,3271,3259,3137,3121,3119) or (closures and not live):
                print("join",n,p,"free",f,"in",len(states),"out",len(live),
                      "zero present",0 in live,"seconds",round(monotonic()-start,1),flush=True)
            states = live
            used |= supp
            if goal & ~used:
                continue
            raw_used = uncollapse(used)
            required = interval(3137,N-3137)
            assert raw_used & required == required
            keep = []
            for z in states:
                raw_ones = uncollapse(z)
                if raw_ones & required not in (0,required):
                    keep.append(z)
                    continue
                value = int(bool(raw_ones & required))
                same = raw_used & (raw_ones if value else ~raw_ones)
                left,right = 3137,N-3137
                while left and same & (1 << (left-1)):
                    left -= 1
                while right < n and same & (1 << (right+1)):
                    right += 1
                closures.append((p,value,left,right,z == 0))
            if len(states) != len(keep):
                print("closure",n,"at",p,"removed",len(states)-len(keep),
                      "still live",len(keep),flush=True)
            states = keep
        print("ROW",n,"closures (prime,value,left,right,all assigned zero)",closures,
              "unresolved",len(states),"B",B,flush=True)

with tempfile.TemporaryDirectory() as d:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc is not None
    path = str(Path(d)/"join.so")
    subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC","-x","c++","-","-o",path],
                   input=cpp,text=True,check=True)
    run(ct.CDLL(path))
```
