```python
import ctypes as ct
import shutil
import subprocess
import tempfile
import time
from fractions import Fraction
from math import comb
from pathlib import Path

import numpy as np
from sympy import primerange

# Exact four-list join. For large joins, partition by the first residue.
# Only one residue bucket's hash table is resident at a time.
cpp = r"""
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
using U = uint64_t;
using I = uint32_t;
struct E { U k; I m; };
constexpr U H = 0x8000800080008000ULL, ONE = 0x0001000100010001ULL;
static inline U add(U x, U y, U p) {
    U v = x+y;
    return v - (((((v|H)-ONE*p)&H)>>15)*p);
}
static inline U hashkey(U x) {
    x ^= x >> 29;
    x *= 0x9e3779b97f4a7c15ULL;
    return x ^ (x >> 32);
}
static std::vector<E> words(const U *cols, int off, int d, U p, bool neg) {
    std::vector<E> v(I(1)<<d);
    v[0] = {0,0};
    for (int j=0;j<d;++j) {
        I h = I(1)<<j;
        U k = cols[off+j];
        if (neg) k = add(ONE*p-k,0,p);
        for (I i=0;i<h;++i) v[h+i] = {add(v[i].k,k,p),h+i};
    }
    return v;
}
static std::vector<I> group(std::vector<E>& w, int p, bool split) {
    if (!split) return {0,I(w.size())};
    std::vector<I> start(p+1);
    for (auto e:w) ++start[1+(e.k&65535)];
    for (int j=1;j<=p;++j) start[j]+=start[j-1];
    auto pos=start;
    std::vector<E> tmp(w.size());
    for (auto e:w) tmp[pos[e.k&65535]++]=e;
    w.swap(tmp);
    return start;
}
extern "C" size_t solve(const U *cols, int f, int p, U target,
                        int split, U **out) {
    int h=f/2, g=f-h;
    int a=split ? std::max(0,h-std::min(18,(h+8)/2)) : 0;
    int c=split ? std::max(0,g-std::min(18,(g+8)/2)) : 0;
    auto A=words(cols,0,a,p,false), B=words(cols,a,h-a,p,false);
    auto C=words(cols,h,c,p,true), D=words(cols,h+c,g-c,p,true);
    for(auto &e:C) e.k=add(e.k,target,p);
    auto bi=group(B,p,split), di=group(D,p,split);
    auto bucket=[&](int u,U k) {
        if (!split) return 0;
        int b=u-int(k&65535);
        return b<0 ? b+p : b;
    };
    std::vector<U> keys, ans;
    std::vector<I> masks;
    for(int u=0;u<(split?p:1);++u) {
        size_t count=0;
        for(auto e:A) {
            int b=bucket(u,e.k);
            count+=bi[b+1]-bi[b];
        }
        if(!count) continue;
        size_t cap=2;
        while(cap<count+count/2+1) cap*=2;
        keys.assign(cap,~U(0));
        masks.resize(cap);
        size_t mod=cap-1;
        for(auto e:A) {
            int b=bucket(u,e.k);
            for(I j=bi[b];j<bi[b+1];++j) {
                U k=add(e.k,B[j].k,p);
                size_t s=hashkey(k)&mod;
                while(keys[s]!=~U(0)) s=(s+1)&mod;
                keys[s]=k;
                masks[s]=e.m|(B[j].m<<a);
            }
        }
        for(auto e:C) {
            int b=bucket(u,e.k);
            for(I j=di[b];j<di[b+1];++j) {
                U k=add(e.k,D[j].k,p);
                size_t s=hashkey(k)&mod;
                while(keys[s]!=~U(0)) {
                    if(keys[s]==k)
                        ans.push_back(U(masks[s])|(U(e.m|(D[j].m<<c))<<h));
                    s=(s+1)&mod;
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
extern "C" void release(U *p) { std::free(p); }
"""

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def interval(a, b):
    return ((1 << (b-a+1))-1) << a

def setup(n):
    rep = list(range(n+1))
    def root(k):
        while rep[k] != k:
            k = rep[k]
        return k
    for order, d in ((8252,2063),(8254,4127)):
        for s in range(n-order+1):
            for k in range(s+d, s+order+1, d):
                x,y = sorted((root(s),root(k)))
                rep[y] = x
    aliases = [(k,root(k)) for k in range(n+1) if root(k) != k]
    def collapse(x):
        for k,r in aliases:
            if x & (1 << k):
                x = (x ^ (1 << k)) | (1 << r)
        return x
    def support(p):
        a,r = divmod(n-3,p)
        return collapse(sum(interval(j*p,j*p+r+3) for j in range(a+1)))
    prior = {4111,4099,4093,4091,4079,4073}
    used = support(8147)
    for p in prior:
        used |= support(p)
    pool = {int(p):support(int(p)) for p in primerange(3001,8147)
            if p not in prior and (n-3)//p in (1,2) and (n-3)%p+3 < p}
    N = n if n%2 else n-1
    goal = collapse(interval(3137,N-3137))
    return aliases, used, pool, goal, N

def columns(n,p,aliases):
    a,r = divmod(n-3,p)
    inv = [0,1]
    row = [1]
    for i in range(1,r+1):
        if i >= 2:
            inv.append(-(p//i)*inv[p%i] % p)
        row.append(-row[-1]*(r+1-i)*inv[i] % p)
    C = np.zeros((n+1,4),dtype=np.int32)
    b = np.array(row,dtype=np.int32)
    for j in range(a+1):
        v = (((-1)**j*comb(a,j))*b) % p
        for s in range(4):
            k = j*p+s
            C[k:k+r+1,s] = v
    for k,i in aliases:
        C[i] += C[k]
        C[k] = 0
    return C % p

def pack(v):
    return sum(int(x) << (16*s) for s,x in enumerate(v))

def execute(lib):
    U = ct.c_uint64
    ptr = ct.POINTER(U)
    lib.solve.argtypes = [ptr,ct.c_int,ct.c_int,U,ct.c_int,ct.POINTER(ptr)]
    lib.solve.restype = ct.c_size_t
    lib.release.argtypes = [ptr]
    lib.release.restype = None
    def solve(cols,p,target,split):
        w = (U*len(cols))(*cols)
        out = ptr()
        count = lib.solve(w,len(cols),p,pack(target),split,ct.byref(out))
        ans = out[:count] if count else []
        lib.release(out)
        return ans

    # Compare both join paths with direct enumeration, including duplicate keys.
    test = np.array([[(j*j+s*j+2*s)%7 for s in range(4)]
                     for j in [0,2,4,0,1,6,3,1,4,2,5,0]],dtype=np.int64)
    test[3] = 0
    target = test[[1,4,6]].sum(axis=0)%7
    want = [m for m in range(1<<len(test))
            if np.array_equal(test[list(indices(m))].sum(axis=0)%7,target)]
    for split in (0,1):
        assert sorted(solve([pack(v) for v in test],7,target,split)) == want
    print("both exact joins passed duplicate-key enumeration",flush=True)

    clock = time.monotonic()
    for n in range(8252,8256):
        aliases,used,pool,goal,N = setup(n)
        q = Fraction(3136,N-3136+1)
        bound = q/(1-q*q)+2*q*(1+q*q)/((N-6272)*(1-q*q)**2)
        assert bound < 1
        states = [0]  # turn 2: unique all-zero restriction after 4073
        closed = 0
        lastzero = 4073
        print("starting",n,"B",bound,flush=True)
        while pool and states:
            p = min(pool,key=lambda p:((pool[p]&~used).bit_count(),-p))
            supp = pool.pop(p)
            free = list(indices(supp & ~used))
            f = len(free)
            if f>62 or time.monotonic()-clock>235:
                print("STOP before",n,p,"free",f,"states",len(states),
                      "last unique-zero checkpoint",lastzero,flush=True)
                return
            C = columns(n,p,aliases)
            cols = [pack(C[k]) for k in free]
            old = supp & used
            cache = {}
            live = []
            for z in states:
                ix = list(indices(z & old))
                target = tuple((-C[ix].sum(axis=0,dtype=np.int64))%p)
                if target not in cache:
                    masks = solve(cols,p,target,int(f>=35))
                    extra = []
                    for m in masks:
                        ks = [free[j] for j in indices(m)]
                        assert np.array_equal(C[ks].sum(axis=0,dtype=np.int64)%p,target)
                        extra.append(sum(1<<k for k in ks))
                    cache[target] = extra
                live.extend(z|e for e in cache[target])
            used |= supp
            oldcount = len(states)
            states = live
            if len(states)==1 and states[0]==0:
                lastzero=p
            if f>=40 or len(states)!=oldcount or p==3137:
                print("join",n,p,"free",f,"in",oldcount,"out",len(states),
                      "elapsed",round(time.monotonic()-clock,1),flush=True)
            if not (goal & ~used):
                keep = [z for z in states if (z&goal) not in (0,goal)]
                cut = len(states)-len(keep)
                if cut:
                    print("block closure",n,p,"cut",cut,"remain",len(keep),flush=True)
                closed += cut
                states = keep
        print("ROW",n,"block closures",closed,"unresolved",len(states),
              "elapsed",round(time.monotonic()-clock,1),flush=True)

with tempfile.TemporaryDirectory() as d:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if cc is None:
        print("No C++ compiler; native bucket join not run.")
    else:
        libpath = str(Path(d)/"join.so")
        subprocess.run([cc,"-O3","-std=c++17","-shared","-fPIC","-x","c++","-",
                        "-o",libpath],input=cpp,text=True,check=True)
        execute(ct.CDLL(libpath))
```
