```python
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import os
import shlex
import subprocess
import numpy as np

P = 2**31 - 1
T0 = 273
# Turn 2 proves exclusion for t >= cutoff throughout each band.
bands = [(96, 1098), (112, 1583), (128, 2107), (144, 2776),
         (160, 3552), (176, 4253), (192, 5267)]

src = r"""
#include <stdint.h>
#include <string.h>
#define P 2147483647u
#define CAP (1u<<19)
#define MAXT 150000
static uint32_t head[CAP], bloom[CAP], next[MAXT], key[MAXT];
static uint32_t mask;
static uint16_t triple[MAXT][3];

static inline uint32_t plus(uint32_t a, uint32_t b) {
    uint32_t s = a+b;
    return s >= P ? s-P : s;
}
void setup(int m) {
    uint32_t cnt = 0, cap = 1;
    for (int i=2;i<m;i+=2)
        for (int j=i+2;j<m;j+=2)
            for (int k=j+2;k<m;k+=2) {
                ++cnt;
                triple[cnt][0]=i; triple[cnt][1]=j; triple[cnt][2]=k;
            }
    while (cap<cnt) cap*=2;
    mask=cap-1;
}
static void walk(const uint32_t *b, uint32_t *v, int L) {
    for (int i=0;i<L;i++)
        v[i]=plus(plus(b[i],b[i]),plus(b[i?i-1:L-1],b[i+1<L?i+1:0]));
}
/* b enters as B_(h-1) and leaves as B_(h+14). */
void sweep(int m, uint32_t *b, uint64_t *one, uint64_t *two) {
    uint32_t v[384], tmp[384], id=0;
    int L=2*m;
    walk(b,v,L);
    memset(head,0,(mask+1)*sizeof(*head));
    memset(bloom,0,(mask+1)*sizeof(*bloom));
    for (int i=2;i<m;i+=2)
        for (int j=i+2;j<m;j+=2) {
            uint32_t a=plus(v[i],v[j]);
            for (int k=j+2;k<m;k+=2) {
                uint32_t x=plus(a,v[k]), u=x&mask;
                ++id; key[id]=x; next[id]=head[u]; head[u]=id;
                bloom[u]|=1u<<(x>>26);
            }
        }
    for (int i=1;i<m;i+=2)
        for (int j=i+2;j<m;j+=2) {
            uint32_t a=plus(v[i],v[j]);
            for (int k=j+2;k<m;k+=2) {
                uint32_t x=plus(a,v[k]), u=x&mask;
                if (!(bloom[u] & (1u<<(x>>26)))) continue;
                for (uint32_t r=head[u];r;r=next[r]) if (key[r]==x) {
                    ++*one;
                    const uint16_t *e=triple[r];
                    if (plus(plus(b[e[0]],b[e[1]]),b[e[2]])==
                        plus(plus(b[i],b[j]),b[k])) ++*two;
                }
            }
        }
    for (int i=0;i<7;i++) { walk(v,tmp,L); walk(tmp,v,L); }
    memcpy(b,v,L*sizeof(*b));
}
"""

def row(d):
    x = 1
    for k in range(d+1):
        yield x
        x = x*(d-k)//(k+1)

def exact_survivors(t, m):
    h, L = 15*t+2, 2*m
    coords = []
    for s in (h, h-1):
        b = [0]*L
        for k, c in enumerate(row(2*s)):
            b[(k-s) % L] += c
        coords.append(b)
    def values(start):
        for i,j,k in combinations(range(start,m,2),3):
            yield tuple(b[i]+b[j]+b[k] for b in coords), (i,j,k)
    even = dict(values(2))
    for v,O in values(1):
        if v not in even:
            continue
        E = even[v]
        R = {a % L for x in E+O for a in (x,-x)}
        mom = [0]*4
        for k,c in enumerate(row(2*h)):
            if (k-h) % L in R:
                u = (-1 if k&1 else 1)*c
                for j in range(4):
                    mom[j] += u
                    u *= k
        assert mom == [0]*4
        print("EXACT", t,m,2*h,E,O, "common vector",tuple(map(hex,v)),
              "paper moments",mom,flush=True)
        return True
    return False

def run(lib):
    lib.setup.argtypes = [C.c_int]
    lib.sweep.argtypes = [C.c_int, C.POINTER(C.c_uint32),
                          C.POINTER(C.c_uint64), C.POINTER(C.c_uint64)]
    lib.setup.restype = lib.sweep.restype = None
    h0 = 15*T0+2
    init = np.array([x % P for x in row(2*h0-2)],dtype=np.int64)
    offsets = np.arange(1-h0,h0,dtype=np.int64)
    start = monotonic()
    one, two = C.c_uint64(), C.c_uint64()
    blocks = profiles = 0
    for m in range(81,193):
        L = 2*m
        stop = next(s for b,s in bands if m <= b)
        a = np.zeros(L,dtype=np.int64)
        np.add.at(a,offsets % L,init)
        b = (a % P).astype(np.uint32)
        lib.setup(m)
        ptr = b.ctypes.data_as(C.POINTER(C.c_uint32))
        ne, no = comb((m-1)//2,3), comb(m//2,3)
        assert ne < 150000 and ne < 2**19
        for t in range(T0,stop):
            last = two.value
            lib.sweep(m,ptr,C.byref(one),C.byref(two))
            blocks += 1
            profiles += ne*no
            if two.value != last and exact_survivors(t,m):
                return
            if (t-T0)%64 == 0 and monotonic()-start > 268:
                print("TIME LIMIT: all m=81..",m-1,"settled; partial m",m,
                      "t=273..",t,"blocks",blocks,"profile choices",profiles,
                      "modular hits",one.value,two.value,flush=True)
                return
        if m in (96,112,128,144,160,176,192):
            print("all t>=273 settled for m=81..",m,"new blocks",blocks,
                  "profile choices",profiles,"modular hits",one.value,two.value,
                  "elapsed",round(monotonic()-start,1),flush=True)

with TemporaryDirectory() as d:
    c, so = Path(d)/"scan.c", Path(d)/"scan.so"
    c.write_text(src)
    subprocess.run(shlex.split(os.environ.get("CC","cc"))+
                   ["-O3","-std=c99","-fPIC","-shared",str(c),"-o",str(so)],
                   check=True)
    run(C.CDLL(str(so)))
```
