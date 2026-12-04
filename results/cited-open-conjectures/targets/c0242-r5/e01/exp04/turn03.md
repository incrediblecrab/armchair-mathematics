```python
import ctypes
import os
import shutil
import subprocess
import sys
import tempfile
import time
from itertools import combinations
from math import comb
import numpy as np

P = 16777213
caps = [(65, 96, 668), (97, 112, 953), (113, 128, 1246),
        (129, 144, 1665), (145, 160, 2177), (161, 176, 2594),
        (177, 192, 3208)]
deadline = time.monotonic() + 265

# Each 32-bit lane represents one coefficient modulo 2^24-3.
src = r"""
#include <stdint.h>
#include <string.h>
#define P 16777213u
static uint64_t bloom[262144], keys[150000];
static int heads[262144], next[150000];
static inline uint64_t add(uint64_t a, uint64_t b) {
    uint64_t v=a+b;
    uint64_t carry=((v+UINT64_C(0x300000003))>>24)&UINT64_C(0x100000001);
    return v-carry*P;
}
int64_t scan(int m, const int64_t *cur, const int64_t *prev) {
    uint64_t w[192];
    for (int i=1;i<m;i++) w[i]=((uint64_t)prev[i]<<32)+(uint64_t)cur[i];
    int e=(m-1)/2, N=e*(e-1)*(e-2)/6, size=1, used=0;
    while(size<N) size*=2;
    memset(bloom,0,size*sizeof(*bloom));
    memset(heads,0,size*sizeof(*heads));
    int64_t matches=0;
    for(int p=0;p<2;p++) {
        for(int i=p?1:2;i<m-4;i+=2) for(int j=i+2;j<m-2;j+=2) {
            uint64_t ij=add(w[i],w[j]);
            for(int k=j+2;k<m;k+=2) {
                uint64_t z=add(ij,w[k]), bit=UINT64_C(1)<<((z>>32)&63);
                unsigned b=(unsigned)z&(size-1);
                if(!p) {
                    bloom[b]|=bit;
                    keys[used]=z;
                    next[used]=heads[b];
                    heads[b]=++used;
                } else if(bloom[b]&bit) {
                    for(int t=heads[b];t;t=next[t-1]) matches+=(keys[t-1]==z);
                }
            }
        }
    }
    return matches;
}
"""

def rowsum(r, L):
    a = [0]*L
    b = 1
    for i in range(2*r+1):
        a[(i-r) % L] += b
        b = b*(2*r-i)//(i+1)
    return a

def resolve(m, s, cur, prev, expected):
    h, L = 15*s+2, 2*m
    def key(t):
        return tuple(sum(int(row[j]) for j in t) % P for row in (cur, prev))
    ev = {}
    for A in combinations(range(2, m, 2), 3):
        ev.setdefault(key(A), []).append(A)
    exact = [rowsum(r, L) for r in (h, h-1)]
    found = 0
    for B in combinations(range(1, m, 2), 3):
        for A in ev.get(key(B), ()):
            found += 1
            if all(sum(row[j] for j in A) == sum(row[j] for j in B) for row in exact):
                residues = {j % L for x in A+B for j in (x, -x)}
                moments = [0]*4
                b = 1
                for k in range(2*h+1):
                    if (k-h) % L in residues:
                        a = (-b if k & 1 else b)
                        for d in range(4):
                            moments[d] += a
                            a *= k
                    b = b*(2*h-k)//(k+1)
                assert moments == [0]*4
                print("COUNTEREXAMPLE:", s, 2*h, m, A, B, moments, flush=True)
                sys.exit(0)
    assert found == expected

def power(m, r):
    L = 2*m
    def mul(a,b):
        c = np.convolve(a,b)
        c[:L-1] += c[L:]
        return c[:L] % P
    v = np.zeros(L,dtype=np.int64)
    v[0] = 1
    a = v.copy()
    a[0], a[1], a[-1] = 2,1,1
    while r:
        if r&1:
            v = mul(v,a)
        r >>= 1
        if r:
            a = mul(a,a)
    return v

def indices(start,m):
    return np.array(list(combinations(range(start,m,2),3)), dtype=np.intp).T.copy()

def numpy_scan(c, v, E, O):
    def pack(t):
        x,y,z = t
        return (((v[x]+v[y]+v[z]) % P) << 32) + ((c[x]+c[y]+c[z]) % P)
    e, o = np.sort(pack(E)), pack(O)
    return int((np.searchsorted(e,o,'right')-np.searchsorted(e,o)).sum())

step = np.array([comb(30,t) % P for t in range(31)],dtype=np.int64)
with tempfile.TemporaryDirectory() as td:
    scan = None
    cc = shutil.which('cc') or shutil.which('gcc') or shutil.which('clang')
    if cc:
        so = os.path.join(td,'scan.so')
        proc = subprocess.run([cc,'-O3','-std=c99','-shared','-fPIC','-x','c','-','-o',so],
                              input=src,text=True,capture_output=True)
        if proc.returncode == 0:
            lib = ctypes.CDLL(so)
            scan = lib.scan
            arr = np.ctypeslib.ndpointer(dtype=np.int64, ndim=1, flags='C_CONTIGUOUS')
            scan.argtypes = [ctypes.c_int, arr, arr]
            scan.restype = ctypes.c_int64
        else:
            print("Compiler unavailable:", proc.stderr[:250])
    print("backend:", "compiled exact hash" if scan else "numpy",flush=True)
    if scan:
        rng = np.random.default_rng(20261203)
        for m in (65,96,129,192):
            c,v = (rng.integers(P-18,P,size=2*m,dtype=np.int64) for _ in range(2))
            assert scan(m,c,v) == numpy_scan(c,v,indices(2,m),indices(1,m))
    cases = pairs = hits = 0
    for a,b,cap in caps:
        for m in range(a,b+1):
            s0 = 401 if m <= 112 else 273
            v = power(m,15*s0+1)
            if not scan:
                E,O = indices(2,m),indices(1,m)
            count = comb((m-1)//2,3)*comb(m//2,3)
            for s in range(s0,cap):
                if s % 32 == 0 and time.monotonic() > deadline:
                    print("STOP before", (m,s), "all lower m closed; cases, pairs, modular, integer:",
                          cases,pairs,hits,0,flush=True)
                    sys.exit(0)
                c = (np.roll(v,1)+2*v+np.roll(v,-1)) % P
                got = scan(m,c,v) if scan else numpy_scan(c,v,E,O)
                if got:
                    resolve(m,s,c,v,got)
                hits += got
                cases += 1
                pairs += count
                v = np.convolve(np.concatenate((v[-15:],v,v[:15])),step,'valid') % P
            if m % 8 == 0:
                print("all s closed through m",m,"new cases, pairs, modular, integer:",
                      cases,pairs,hits,0,flush=True)
```
