```python
import bisect
import ctypes
import hashlib
import itertools
import math
import os
import random
import shutil
import subprocess
import tempfile
import time
from functools import cache
from pathlib import Path

import numpy as np

start = time.monotonic()
tmp = tempfile.TemporaryDirectory(prefix="ps28-", dir=".")
work = Path(tmp.name).resolve()
P = (1 << 61) - 1
K = 128
BLOCK = 2_000_000

# Each run is self-contained. A rank identifies a tree before any bucketing.
forest = [[()]]
children, groups = [], [range(0)]
for n in range(1, 15):
    row = forest[n-1]
    groups.append(range(len(children), len(children) + len(row)))
    children.extend(row)
    if n < 14:
        forest.append([
            prefix + (i,)
            for k in range(1, n+1)
            for prefix in forest[n-k]
            for i in range(max(groups[k].start, prefix[-1] if prefix else 0),
                           groups[k].stop)
        ])
C = list(map(len, groups))
assert C[1:] == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]

def profiles_of(rem, low):
    if not rem:
        yield ()
    for k in range(low, min(rem, 13)+1):
        for rest in profiles_of(rem-k, k):
            yield (k,) + rest

profiles = list(profiles_of(27, 1)) + [(14,14)]
def count(s):
    return math.prod(math.comb(C[k]+e-1, e) for k,g in itertools.groupby(s)
                     for e in [sum(1 for _ in g)])
starts = [0, *itertools.accumulate(map(count, profiles))]
TOTAL = starts[-1]
assert starts[-2:] == [1479817181, 2023443032]
assert shutil.disk_usage(work).free > 8*TOTAL + 2_000_000_000

def multiply(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return [v % P for v in c]

@cache
def table(q):
    l = [0] + [pow(1-q**j,-1,P) for j in range(1,29)]
    h = []
    for ch in children:
        f = [1]
        for i in ch:
            f = multiply(f, h[i])
        s = sum(x*l[j] for j,x in enumerate(f,1)) % P
        h.append([s] + [(-x)%P for x in f])
    data = np.zeros((len(h),15), dtype=np.uint64)
    for i,row in enumerate(h):
        data[i,:len(row)] = row
    return data, np.array(l,dtype=np.uint64)

src = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
typedef uint64_t U;
typedef __uint128_t W;
#define P ((((U)1)<<61)-1)
static const int N[15]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973};
static inline U red(W x) {
    U v=((U)x&P)+((U)(x>>61)&P)+(U)(x>>122);
    v=(v&P)+(v>>61);
    return v>=P?v-P:v;
}
static inline U dot(const U *a,const U *b,int n) {
    W x=0;
    for(int i=0;i<n;i++) x+=(W)a[i]*b[i];
    return red(x);
}
typedef struct {
    const U *H,*L;
    U *out,*ways[28];
    int s[28],m,off[15],bic;
} Ctx;

static void emit(Ctx *c,const U *w,int k,int lo,int hi) {
    const U *h=c->H+15*(c->off[k]+lo);
    #define CASE(K) case K: for(int i=lo;i<hi;i++,h+=15) *c->out++=dot(w,h,K+1); break;
    switch(k) {
        CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7)
        CASE(8) CASE(9) CASE(10) CASE(11) CASE(12) CASE(13) CASE(14)
    }
    #undef CASE
}
static void walk(Ctx *c,int d,int lo,U begin,U end,const U *f,int deg) {
    int t=c->s[d],k=c->s[c->m-1],pen=(d==c->m-2);
    U *ways=c->ways[d],base=ways[lo],mom[29];
    if(pen && !c->bic)
        for(int j=0;j<=t+k;j++) mom[j]=dot(f,c->L+1+j,deg+1);
    int v=lo;
    if(begin) {
        int upper=N[t];
        while(v+1<upper) {
            int mid=(v+upper)/2;
            if(base-ways[mid]<=begin) v=mid; else upper=mid;
        }
    }
    for(;v<N[t];v++) {
        U left=base-ways[v],right=base-ways[v+1];
        if(left>=end) break;
        U a=begin>left?begin-left:0,b=(end<right?end:right)-left;
        int low=t==c->s[d+1]?v:0;
        const U *h=c->H+15*(c->off[t]+v);
        if(pen) {
            U w[15];
            if(c->bic) {
                w[0]=h[0];
                for(int j=1;j<=k;j++) {
                    U x=dot(h+1,c->L+1+j,t);
                    w[j]=x?P-x:0;
                }
            } else {
                for(int j=0;j<=k;j++) w[j]=dot(h,mom+j,t+1);
            }
            emit(c,w,k,low+(int)a,low+(int)b);
        } else {
            U prod[29];
            for(int j=0;j<=deg+t;j++) {
                W x=0;
                int a0=j>t?j-t:0,b0=j<deg?j:deg;
                for(int i=a0;i<=b0;i++) x+=(W)f[i]*h[j-i];
                prod[j]=red(x);
            }
            walk(c,d+1,low,a,b,prod,deg+t);
        }
    }
}
U generate(const U *H,const U *L,int m,const int *s,U a,U b,U expected,U *out) {
    Ctx c={0};
    c.H=H; c.L=L; c.m=m; c.out=out;
    c.bic=(m==2 && s[0]==14 && s[1]==14);
    for(int t=1;t<=14;t++) c.off[t]=c.off[t-1]+N[t-1];
    if(m<2 || m>27 || a>=b || b>expected) return 0;
    for(int d=m-1;d>=0;d--) {
        int t=s[d],n=N[t]; c.s[d]=t;
        c.ways[d]=calloc((size_t)n+1,sizeof(U));
        if(!c.ways[d]) abort();
        for(int i=n-1;i>=0;i--)
            c.ways[d][i]=c.ways[d][i+1]+(d==m-1?1:c.ways[d+1][t==s[d+1]?i:0]);
    }
    if(c.ways[0][0]==expected) { U one=1; walk(&c,0,0,a,b,&one,0); }
    for(int d=0;d<m;d++) free(c.ways[d]);
    return (U)(c.out-out);
}
void partition(const U *in,size_t n,U *out,U *ends) {
    U cur[128]={0};
    for(size_t i=0;i<n;i++) cur[in[i]>>54]++;
    U total=0;
    for(int k=0;k<128;k++) { U a=cur[k];cur[k]=total;total+=a;ends[k]=total; }
    for(size_t i=0;i<n;i++) { U x=in[i];out[cur[x>>54]++]=x; }
}
"""
(work/"e.c").write_text(src)
subprocess.run(["cc","-O3","-march=native","-std=c11","-shared","-fPIC",
                str(work/"e.c"),"-o",str(work/"e.so")], check=True)
lib = ctypes.CDLL(str(work/"e.so"))
ptr, u = ctypes.c_void_p, ctypes.c_uint64
gen = lib.generate
gen.argtypes = [ptr,ptr,ctypes.c_int,ptr,u,u,u,ptr]
gen.restype = u
partition = lib.partition
partition.argtypes = [ptr,ctypes.c_size_t,ptr,ptr]
partition.restype = None
S = [np.array(s,dtype=np.int32) for s in profiles]

def fill(a,b,q=3):
    assert 0 <= a < b <= TOTAL
    h,l = table(q)
    out = np.empty(b-a,dtype=np.uint64)
    pos,d = a,bisect.bisect_right(starts,a)-1
    while pos<b:
        end = min(starts[d+1],b)
        n = gen(h.ctypes.data,l.ctypes.data,len(S[d]),S[d].ctypes.data,
                pos-starts[d],end-starts[d],starts[d+1]-starts[d],
                out.ctypes.data+8*(pos-a))
        assert n==end-pos, (d,pos,end,n)
        pos,d = end,d+1
    return out

def decode(rank):
    d = bisect.bisect_right(starts,rank)-1
    s = profiles[d]
    rank -= starts[d]
    ids = []
    for j,k in enumerate(s):
        low = ids[-1]-groups[k].start if j and s[j-1]==k else 0
        e = s[j:].count(k)
        tail = count(s[j+e:])
        def ways(i):
            return math.comb(C[k]-i+e-1,e)*tail
        base = ways(low)
        hi = C[k]
        while low+1<hi:
            mid = (low+hi)//2
            if base-ways(mid)<=rank:
                low=mid
            else:
                hi=mid
        rank -= base-ways(low)
        ids.append(groups[k].start+low)
    assert rank==0
    return s,tuple(ids)

@cache
def shape(i):
    return tuple(sorted(shape(j) for j in children[i]))

def encoding(rank):
    s,ids = decode(rank)
    def par(t):
        return "("+"".join(sorted(par(x) for x in t))+")"
    return ("B" if s==(14,14) else "U")+"".join(sorted(par(shape(i)) for i in ids))

def rooted(rank):
    s,ids = decode(rank)
    if s==(14,14):
        return shape(ids[0])+(shape(ids[1]),)
    return tuple(shape(i) for i in ids)

def reference(rank,q):
    # Edge-subset DP, indexed by the order of the component containing the root.
    l = [0]+[pow(1-q**j,-1,P) for j in range(1,29)]
    @cache
    def dp(t):
        a = [0,1]
        for child in t:
            b = dp(child)
            cut = sum(x*l[j] for j,x in enumerate(b)) % P
            new = [x*cut for x in a]+[0]*(len(b)-1)
            for i in range(1,len(a)):
                for j in range(1,len(b)):
                    new[i+j] -= a[i]*b[j]
            a = [x%P for x in new]
        return a
    return sum(x*l[j] for j,x in enumerate(dp(rooted(rank))))%P

def exact(rank):
    # Base-2^192 digits are integer counts, not field residues.
    w, bits = 378, 192
    assert math.comb(w+27,27)<2**bits
    mask = (1 << (bits*(w+1)))-1
    @cache
    def dp(t):
        ch = [dp(v) for v in t]
        a = []
        for c in range(w+1):
            x = 1
            for total,fixed in ch:
                x = (x*(total-fixed[c])) & mask
            a.append((x << (bits*c)) & mask)
        return sum(a)&mask, a
    v = dp(rooted(rank))[0]
    return [(v>>(bits*i))% (1<<bits) for i in range(w+1)]

idx = profiles.index((1,13,13))
slice3 = np.concatenate((fill(starts[idx],starts[idx]+C[13]),
                         fill(starts[-2],starts[-2]+C[14])))
slice3.sort()
assert hashlib.sha256(slice3.astype("<u8",copy=False)).hexdigest() == \
       "96dccb9becd9dd6af754853402ec77cdd324320681e8842742b9584aa0292373"
rng = random.Random(28)
for q in (2,3):
    for r in [0,starts[-2]-1,starts[-2],TOTAL-1]+[rng.randrange(TOTAL) for _ in range(20)]:
        assert int(fill(r,r+1,q)[0])==reference(r,q)
print("validated; profiles",len(profiles),"unique",starts[-2],"bicentroid",
      TOTAL-starts[-2],"elapsed",round(time.monotonic()-start,2),flush=True)

# Residues retain their input order within each disk bucket. The small
# per-block histogram recovers the originating rank block of any tie.
paths = [work/f"b{k:03}.bin" for k in range(K)]
files = [p.open("wb",buffering=0) for p in paths]
perblock = []
grouped = np.empty(BLOCK,dtype=np.uint64)
ends = np.empty(K,dtype=np.uint64)
for b,a in enumerate(range(0,TOTAL,BLOCK)):
    v = fill(a,min(a+BLOCK,TOTAL))
    partition(v.ctypes.data,len(v),grouped.ctypes.data,ends.ctypes.data)
    assert int(ends[-1])==len(v)
    counts = np.diff(ends,prepend=np.uint64(0))
    perblock.append(counts)
    lo = 0
    for f,hi in zip(files,ends.tolist()):
        if hi>lo:
            assert f.write(memoryview(grouped)[lo:hi])==8*(hi-lo)
        lo=hi
    if b in (0,49) or (b+1)%200==0:
        print("generated",a+len(v),"elapsed",round(time.monotonic()-start,2),flush=True)
for f in files:
    f.close()
cum = np.cumsum(np.stack(perblock),axis=0,dtype=np.uint64)
assert sum(map(int,cum[-1]))==TOTAL
print("generation complete",TOTAL,"seconds",round(time.monotonic()-start,2),flush=True)

digest = hashlib.sha256()
tested = distinct = ties = survivors = 0
for k,p in enumerate(paths):
    x = np.fromfile(p,dtype="<u8")
    assert len(x)==int(cum[-1,k])
    x.sort()
    if len(x):
        assert int(x[0])>>54==k==int(x[-1])>>54
    digest.update(memoryview(x))
    hits,mults = np.unique(x[1:][x[1:]==x[:-1]],return_counts=True)
    tested += len(x)
    distinct += len(x)-int(mults.sum())
    if len(hits):
        orig = np.memmap(p,mode="r",dtype="<u8")
        for value,nminus1 in zip(hits,mults):
            pos = np.flatnonzero(orig==value)
            assert len(pos)==int(nminus1)+1
            ranks = []
            for block in np.unique(np.searchsorted(cum[:,k],pos,side="right")):
                a = int(block)*BLOCK
                vals = fill(a,min(a+BLOCK,TOTAL))
                ranks.extend((a+np.flatnonzero(vals==value)).tolist())
            assert len(ranks)==len(pos)
            second = {}
            for r in ranks:
                r2 = int(fill(r,r+1,2)[0])
                assert reference(r,3)==int(value) and reference(r,2)==r2
                second.setdefault(r2,[]).append(r)
                print("q3 tie member",int(value),"rank",r,"canonical",encoding(r),"q2",r2,flush=True)
            ties += math.comb(len(ranks),2)
            for rs in second.values():
                for a,b in itertools.combinations(rs,2):
                    survivors += 1
                    assert encoding(a)!=encoding(b)
                    ca,cb = exact(a),exact(b)
                    diff = next((i for i in range(379) if ca[i]!=cb[i]),None)
                    if diff is None:
                        print("CERTIFIED",encoding(a),encoding(b),"coefficients",ca,flush=True)
                    else:
                        print("split",a,b,diff,ca[diff],cb[diff],flush=True)
        del orig
    p.unlink()
    if (k+1)%16==0:
        print("checked top-seven-bit buckets",k+1,"trees",tested,"distinct",distinct,
              "q3 tied pairs",ties,"elapsed",round(time.monotonic()-start,2),flush=True)
assert tested==TOTAL
print("TOTAL",tested,"DISTINCT_Q3",distinct,"Q3_TIED_PAIRS",ties,
      "Q2_SURVIVING_PAIRS",survivors,"SORTED_LE64_SHA256",digest.hexdigest(),
      "ALL_PAIRS",math.comb(TOTAL,2),"seconds",round(time.monotonic()-start,2),flush=True)
tmp.cleanup()
```
