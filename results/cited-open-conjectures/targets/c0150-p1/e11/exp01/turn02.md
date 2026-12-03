```python
import ctypes as ct
import hashlib
import itertools as it
import math
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict, namedtuple
from functools import cache
from pathlib import Path
import numpy as np

start = time.monotonic()
first_batch = 0
p = 2**61 - 1
w = [0] + [pow(1 - 2**j, -1, p) for j in range(1, 29)]
cap = 5_000_000

def parts(n, lo=1):
    if n == 0:
        yield ()
    for s in range(lo, min(n, 13) + 1):
        for rest in parts(n-s, s):
            yield (s,) + rest

def conv(a, b, mod):
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return [v % mod for v in out]

roots = [[] for _ in range(14)]
kids, H, ell, two = [], [], [], []
for s in range(1, 14):
    for shape in parts(s-1):
        pools = [it.combinations_with_replacement(roots[k], m)
                 for k, m in Counter(shape).items()]
        for blocks in it.product(*pools):
            ch = tuple(it.chain.from_iterable(blocks))
            a = [1]
            for r in ch:
                a = conv(a, H[r], p)
            f = sum(x*w[j] for j, x in enumerate(a, 1)) % p
            roots[s].append(len(kids))
            kids.append(ch)
            H.append([f] + [(-x) % p for x in a])
            ell.append(sum(ell[r] for r in ch) + (not ch))
            two.append(sum(two[r] for r in ch) + (s == 2))

@cache
def ways(shape):
    return math.prod(math.comb(len(roots[k])+m-1, m) for k, m in Counter(shape).items())

@cache
def width(shape):
    d = sum(shape)
    return min(d, 27-d)+1

@cache
def cost(shape):
    return ways(shape)*(8*width(shape)+12)

# A split is just a way to evaluate a profile, never a comparison boundary.
# For a split sharing a size, the largest index on the left must be <=
# the smallest index on the right, both in that shared size.
profiles = sorted(parts(27), key=lambda s: (-ways(s), s))
assert sum(ways(s) for s in profiles) == 1479817181
used, plan = set(), []
for shape in profiles:
    opts = {(shape[:i], shape[i:]) for i in range(1, len(shape))}
    types = sorted(set(shape))
    for mask in range(1, 1 << (len(types)-1)):
        subset = {k for i, k in enumerate(types) if (mask >> i) & 1}
        opts.add((tuple(k for k in shape if k in subset),
                  tuple(k for k in shape if k not in subset)))
    a, b = min(opts, key=lambda ab: (
        sum(cost(x) for x in ab if x not in used),
        sum(cost(x) for x in ab), ab))
    shared = bool(set(a) & set(b))
    assert not shared or (set(a) & set(b) == {a[-1]} and a[-1] == b[0])
    plan.append((a, b, shared))
    used.update((a, b))

native_src = r"""
#include <stdint.h>
#include <stddef.h>
typedef uint64_t U;
typedef __uint128_t V;
#define M ((((U)1)<<61)-1)
static inline U red(V s) {
    U t=((U)s&M)+((U)(s>>61)&M)+(U)(s>>122);
    t=(t&M)+(t>>61); return t>=M?t-M:t;
}
typedef struct {
    const int *shape,*off;
    const U *roots,*w;
    U *out;
    uint32_t *meta;
    int k,d,width,n;
} Builder;
static void walk(Builder *b,int h,int degree,const U *a,int first,int last,
                 int leaves,int twos) {
    if(h==b->k) {
        size_t row=b->n++;
        U *dst=b->out+row*b->width;
        if(b->d<=13) {
            for(int j=0;j<=degree;j++) dst[j]=a[j];
        } else {
            for(int j=0;j<b->width;j++) {
                V s=0;
                for(int i=0;i<=degree;i++) s+=(V)a[i]*b->w[1+i+j];
                dst[j]=red(s);
            }
        }
        b->meta[3*row]=32*leaves+twos;
        b->meta[3*row+1]=first; b->meta[3*row+2]=last;
        return;
    }
    int t=b->shape[h], lo=h && t==b->shape[h-1]?last:b->off[t];
    for(int r=lo;r<b->off[t+1];r++) {
        const U *info=b->roots+16*(size_t)r, *g=info+2;
        U next[28];
        for(int j=0;j<=degree+t;j++) {
            V s=0;
            int k0=j>degree?j-degree:0, k1=j<t?j:t;
            for(int k=k0;k<=k1;k++) s+=(V)a[j-k]*g[k];
            next[j]=red(s);
        }
        walk(b,h+1,degree+t,next,h?first:r,r,leaves+info[0],twos+info[1]);
    }
}
int table(int k,int d,int width,const int *shape,const int *off,const U *roots,
          const U *w,U *out,uint32_t *meta) {
    Builder b={shape,off,roots,w,out,meta,k,d,width,0};
    U one=1; walk(&b,0,0,&one,0,0,0,0); return b.n;
}
#define DOT(D) case D: { \
    for(int i=0;i<m;i++) { \
        const U *ai=a+(size_t)i*D; \
        for(int j=lo?lo[i]:0;j<n;j++) { \
            const U *bj=b+(size_t)j*D; V s=0; \
            for(int k=0;k<D;k++) s+=(V)ai[k]*bj[k]; \
            *dst++=red(s); \
        } \
    } break; }
size_t pairs(int d,int m,int n,const U *a,const U *b,const int *lo,U *dst) {
    U *base=dst;
    switch(d) {
        DOT(1) DOT(2) DOT(3) DOT(4) DOT(5) DOT(6) DOT(7)
        DOT(8) DOT(9) DOT(10) DOT(11) DOT(12) DOT(13) DOT(14)
    }
    return dst-base;
}
"""

Group = namedtuple("Group", "shape key z rank first last")
def rows(shape):
    pools = [it.combinations_with_replacement(roots[k], m)
             for k, m in Counter(shape).items()]
    for blocks in it.product(*pools):
        yield tuple(it.chain.from_iterable(blocks))

@cache
def recover(shape, rank):
    return next(it.islice(rows(shape), rank, None))

def reference(ch):
    a = [1]
    for r in ch:
        a = conv(a, H[r], p)
    return sum(x*w[j] for j, x in enumerate(a, 1)) % p

@cache
def code(r):
    return "(" + "".join(sorted(code(v) for v in kids[r])) + ")"

def numerator(ch):
    # Signed base-B digits give all coefficients through degree 378.
    bits = 448
    B = 1 << bits
    mod = 1 << (379*bits)
    weights = [0] + [sum(1 << (bits*i) for i in range(0, 379, j))
                     for j in range(1, 29)]
    @cache
    def msg(children):
        a = [1]
        for r in children:
            a = conv(a, msg(kids[r]), mod)
        return [sum(x*weights[j] for j, x in enumerate(a, 1)) % mod] + [-x for x in a]
    v = msg(ch)[0]
    for j in range(1, 29):
        v = (v - (v << (bits*j))) % mod
    cs = []
    for _ in range(379):
        d = v & (B-1)
        if d >= B//2:
            d -= B
        cs.append(d)
        v = (v-d) >> bits
    assert 2**28 * math.comb(406, 28) < B//2
    assert sum(cs) == math.factorial(28)
    return cs

with tempfile.TemporaryDirectory(prefix="ps28u-", dir=".") as tmp:
    cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    assert cc, "native C compiler required for this run"
    libpath = Path(tmp).resolve()/"screen.so"
    sub = subprocess.run([cc, "-O3", "-std=c99", "-fPIC",
                          "-dynamiclib" if sys.platform == "darwin" else "-shared",
                          "-x", "c", "-", "-o", str(libpath)],
                         input=native_src, capture_output=True, text=True)
    if sub.returncode:
        raise RuntimeError(sub.stderr)
    lib = ct.CDLL(str(libpath))
    ptr, ci = ct.c_void_p, ct.c_int
    lib.table.argtypes = [ci, ci, ci] + [ptr]*6
    lib.table.restype = ci
    lib.pairs.argtypes = [ci, ci, ci] + [ptr]*4
    lib.pairs.restype = ct.c_size_t
    info = np.zeros((len(kids), 16), dtype=np.uint64)
    for r in range(len(kids)):
        info[r, :2] = ell[r], two[r]
        info[r, 2:2+len(H[r])] = H[r]
    off = np.asarray([0] + [roots[s][0] for s in range(1, 14)] + [len(kids)], dtype=np.int32)
    weights = np.asarray(w, dtype=np.uint64)
    words = sum(ways(s)*width(s) for s in used)
    store = (np.empty(words, dtype=np.uint64) if words*8 <= 120_000_000 else
             np.memmap(Path(tmp)/"half-tables", dtype=np.uint64, mode="w+", shape=(words,)))
    print("profiles", len(plan), "half-profiles", len(used),
          "half rows", sum(map(ways, used)), "polynomial table bytes", words*8, flush=True)

    tables = {}
    pos = 0
    for shape in sorted(used):
        nr, d = ways(shape), width(shape)
        sh = np.asarray(shape, dtype=np.int32)
        z = np.empty((nr, d), dtype=np.uint64)
        meta = np.empty((nr, 3), dtype=np.uint32)
        assert lib.table(len(sh), sum(shape), d, sh.ctypes.data, off.ctypes.data,
                         info.ctypes.data, weights.ctypes.data, z.ctypes.data, meta.ctypes.data) == nr
        order = np.argsort(meta[:, 0], kind="stable").astype(np.int32)
        mat = store[pos:pos+nr*d].reshape(nr, d)
        pos += nr*d
        np.take(z, order, axis=0, out=mat, mode="clip")
        keys, fst, lst = meta[order].T.copy()
        cuts = np.r_[0, np.flatnonzero(keys[1:] != keys[:-1])+1, nr]
        tables[shape] = [Group(shape, int(keys[i]), mat[i:j], order[i:j], fst[i:j], lst[i:j])
                         for i, j in zip(cuts[:-1], cuts[1:])]
    assert pos == words
    del z, meta

    tasks, sizes = defaultdict(list), Counter()
    for a, b, shared in plan:
        total = 0
        for ga in tables[a]:
            for gb in tables[b]:
                n = len(ga.z)*len(gb.z)
                if shared:
                    n -= int(np.searchsorted(gb.first, ga.last).sum())
                if n:
                    key = ga.key + gb.key
                    tasks[key].append((ga, gb, shared, n))
                    sizes[key] += n
                    total += n
        assert total == ways(tuple(sorted(a+b)))
    batch_order = sorted(tasks)
    assert sum(sizes.values()) == 1479817181
    largest = max(sizes, key=sizes.get)
    print("unique-centroid batches", len(tasks), "largest", divmod(largest, 32),
          sizes[largest], "preparation seconds", round(time.monotonic()-start, 2), flush=True)

    def blocks(key):
        for ga, gb, shared, count in tasks[key]:
            lo = (np.searchsorted(gb.first, ga.last).astype(np.int32) if shared else None)
            m, n = len(ga.z), len(gb.z)
            step = m if count <= cap else max(1, cap//n)
            for i in range(0, m, step):
                j = min(i+step, m)
                lower = None if lo is None else lo[i:j]
                length = count if step == m else (j-i)*n - (0 if lower is None else int(lower.sum()))
                if length:
                    assert 0 < length <= cap
                    yield ga, gb, i, j, lower, length

    def fill(block, out):
        ga, gb, i, j, lo, n = block
        assert len(out) == n
        got = lib.pairs(ga.z.shape[1], j-i, len(gb.z), ga.z[i:].ctypes.data,
                        gb.z.ctypes.data, None if lo is None else lo.ctypes.data, out.ctypes.data)
        assert got == n

    def decode(block, index):
        ga, gb, i, j, lo, n = block
        if lo is None:
            row, col = divmod(index, len(gb.z))
        else:
            ends = np.cumsum(len(gb.z)-lo, dtype=np.int64)
            row = int(np.searchsorted(ends, index, side="right"))
            col = int(lo[row]) + index - (int(ends[row-1]) if row else 0)
        return tuple(sorted(recover(ga.shape, int(ga.rank[i+row])) +
                            recover(gb.shape, int(gb.rank[col]))))

    digest = hashlib.sha256()
    checked = tie_pairs = exact_matches = 0
    next_batch = first_batch
    boundaries = np.arange(1, 32, dtype=np.uint64) << np.uint64(56)
    for bi in range(first_batch, len(batch_order)):
        if time.monotonic()-start > 235 and bi > first_batch:
            break
        key = batch_order[bi]
        N = sizes[key]
        digest.update(bytes(divmod(key, 32)))
        digest.update(N.to_bytes(8, "little"))
        buf = np.empty(min(cap, N), dtype=np.uint64)
        ties = set()

        def scan(sorted_arr):
            digest.update(memoryview(sorted_arr.astype("<u8", copy=False)).cast("B"))
            for k in range(1, len(sorted_arr), 500_000):
                j = min(k+500_000, len(sorted_arr))
                u = sorted_arr[k:j]
                ties.update(map(int, u[u == sorted_arr[k-1:j-1]]))

        with tempfile.TemporaryFile(dir=tmp) as runs_file:
            runs = []
            disk_count = 0
            def spool(length):
                global disk_count
                v = buf[:length]
                v.sort()
                cuts = np.r_[0, np.searchsorted(v, boundaries), length].astype(np.int64)
                runs.append(cuts+disk_count)
                runs_file.seek(8*disk_count)
                v.tofile(runs_file)
                disk_count += length

            used_buf = generated = 0
            for block in blocks(key):
                length = block[-1]
                if length+used_buf > len(buf):
                    spool(used_buf)
                    used_buf = 0
                out = buf[used_buf:used_buf+length]
                fill(block, out)
                if generated == 0:
                    for idx in {0, length-1}:
                        ch = decode(block, idx)
                        assert int(out[idx]) == reference(ch)
                        assert (sum(ell[r] for r in ch), sum(two[r] for r in ch)) == divmod(key, 32)
                used_buf += length
                generated += length
            assert generated == N
            del out
            if runs:
                spool(used_buf)
                assert disk_count == N
                accounted = 0
                for bucket in range(32):
                    n = sum(int(c[bucket+1]-c[bucket]) for c in runs)
                    v = buf[:n] if n <= len(buf) else np.empty(n, dtype=np.uint64)
                    offset = 0
                    for cuts in runs:
                        a, b = map(int, cuts[bucket:bucket+2])
                        if b > a:
                            runs_file.seek(8*a)
                            dst = memoryview(v[offset:offset+b-a]).cast("B")
                            assert runs_file.readinto(dst) == 8*(b-a)
                            offset += b-a
                    assert offset == n
                    v.sort()
                    scan(v)
                    accounted += n
                assert accounted == N
            else:
                assert used_buf == N
                buf.sort()
                scan(buf)
        if ties:
            hits = defaultdict(list)
            for block in blocks(key):
                out = buf[:block[-1]]
                fill(block, out)
                for t in ties:
                    for idx in np.flatnonzero(out == t):
                        hits[t].append(decode(block, int(idx)))
            assert hits.keys() == ties
            for t, children in hits.items():
                assert len(children) >= 2
                certs = []
                for ch in children:
                    assert reference(ch) == t
                    canonical = "(" + "".join(sorted(map(code, ch))) + ")"
                    cs = numerator(ch)
                    assert sum(c*pow(2, j, p) for j, c in enumerate(cs)) % p == (
                        t*math.prod(1-2**j for j in range(1, 29))) % p
                    certs.append((canonical, cs))
                for (c1, v1), (c2, v2) in it.combinations(certs, 2):
                    assert c1 != c2
                    tie_pairs += 1
                    if v1 == v2:
                        exact_matches += 1
                        print("COUNTEREXAMPLE centroid bracket codes:", c1, c2,
                              "common numerator, ascending coefficients:", v1, flush=True)
                    else:
                        j = next(j for j in range(379) if v1[j] != v2[j])
                        print("rejected modular tie", t, c1, c2, "numerator coefficient",
                              j, v1[j], v2[j], flush=True)
        checked += N
        next_batch = bi+1
        if next_batch % 20 == 0:
            print("completed batches", next_batch, "trees", checked,
                  "seconds", round(time.monotonic()-start, 2), flush=True)
    print("UNIQUE-CENTROID RESULT: batch interval", (first_batch, next_batch),
          "of", len(batch_order), "trees screened", checked, "modular tie pairs", tie_pairs,
          "exact matches", exact_matches, "sorted-batch SHA256", digest.hexdigest(),
          "seconds", round(time.monotonic()-start, 2), flush=True)
```
