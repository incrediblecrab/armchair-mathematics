```python
from time import monotonic
from sympy import prevprime
import numpy as np

n, m = 8195, 8192
u = np.uint64
U = sum(1 << (16*s) for s in range(4))
H = U << 15

class Row:
    def __init__(self, r, p):
        self.p, self.Q, self.bias = p, p*U, H-p*U
        c, v = [], 1
        for i in range(r+1):
            c.append(v % p)
            v = -v*(r-i)//(i+1)
        self.cols = [sum(c[k-s] << (16*s) for s in range(4) if 0 <= k-s <= r)
                     for k in range(r+4)]

    def red(self, x):
        if isinstance(x, np.ndarray):
            return x - (((x+u(self.bias)) & u(H)) >> u(15))*u(self.p)
        return x - (((x+self.bias) & H) >> 15)*self.p

    def scale(self, x, f):
        return sum(((((x >> (16*s)) & 65535)*f) % self.p) << (16*s)
                   for s in range(4))

    def sig(self, mask):
        v = 0
        while mask:
            b = mask & -mask
            v = self.red(v+self.cols[b.bit_length()-1])
            mask ^= b
        return v

    def sub(self, cols):
        a = np.zeros(1 << len(cols), dtype=np.uint64)
        for j, v in enumerate(cols):
            k = 1 << j
            a[k:2*k] = self.red(a[:k]+u(v))
        return a

    def bucket(self, cols):
        k, p = (len(cols)+1)//2, self.p
        lo, hi = self.sub(cols[:k]), self.sub(cols[k:])
        order = np.argsort(lo & u(65535)).astype(np.int32)
        vals = lo[order]
        lanes = (vals & u(65535)).astype(np.int32)
        limits = np.searchsorted(np.concatenate((lanes, lanes+p)),
                                 np.arange(2*p+1)).astype(np.int32)
        def shifted(off):
            hs = self.red(hi+u(off))
            offsets = p-(hs & u(65535)).astype(np.int32)
            def get(first, last):
                starts = limits[offsets+first]
                sizes = limits[offsets+last]-starts
                stops = np.cumsum(sizes, dtype=np.int32)
                ci = np.repeat(np.arange(len(hs), dtype=np.int32), sizes)
                idx = np.arange(int(stops[-1]), dtype=np.int32)
                idx += (starts+sizes-stops)[ci]
                idx &= len(lo)-1
                return self.red(hs[ci]+vals[idx]), (ci << k) | order[idx]
            return get
        return shifted

    def joiner(self, lc, rc):
        w = len(lc)
        assert w == len(rc)
        if w <= 19:
            ls, rs = self.sub(lc), self.sub(rc)
            perm = np.argsort(rs)
            keys = rs[perm]
            def join(off):
                ts = self.red(ls+u(off))
                lo = np.searchsorted(keys, ts)
                hits = np.flatnonzero(keys[np.minimum(lo,len(keys)-1)] == ts)
                hi = np.searchsorted(keys, ts[hits], side="right")
                for i, stop in zip(hits, hi):
                    for j in perm[lo[i]:stop]:
                        yield int(i), int(j)
            return join

        lhs, rhs = self.bucket(lc), self.bucket(rc)(0)
        table = np.empty(1 << 20, dtype=np.int32)
        step = max(1, (self.p*(1 << 18)) >> w)
        def slot(x):
            return (((x ^ (x >> u(29)))*u(0x9e3779b97f4a7c15)) >> u(44)).astype(np.int32)
        def join(off):
            get = lhs(off)
            nl = nr = 0
            for first in range(0, self.p, step):
                last = min(self.p, first+step)
                a, am = get(first,last)
                b, bm = rhs(first,last)
                nl += len(a)
                nr += len(b)
                ah, bh = slot(a), slot(b)
                ai = np.arange(len(a), dtype=np.int32)
                bi = np.arange(len(b), dtype=np.int32)
                table.fill(-1)
                while len(ai) and len(bi):
                    table[ah[ai]] = ai
                    jj = table[bh[bi]]
                    keep = jj >= 0
                    bi, jj = bi[keep], jj[keep]
                    for z in np.flatnonzero(a[jj] == b[bi]):
                        yield int(am[jj[z]]), int(bm[bi[z]])
                    slots = ah[ai]
                    rest = ai[table[slots] != ai]
                    table[slots] = -1
                    ai = rest
            assert nl == nr == 1 << w
        return join

# Keep all triples; choose between the next outer-prime and half-size-prime
# constraints by actual number of newly exposed bits per side.
h0, p0 = 7963, 3989
states = [(0,0,0)]
start = monotonic()
steps = 0
while True:
    h, p = int(prevprime(h0)), int(prevprime(p0))
    d, e = p0-p, max(0,h0-2*p)
    g = h0-h
    outer = g <= d+e
    width = g if outer else d+e
    if (width > 30 or width >= 20 and (1 << width)*len(states) > 1 << 30
            or monotonic()-start > 160 and len(states) <= 16):
        print("next options: outer", h, "width", g, "; central", p,
              "width", d+e, "(central wings", d, "outer wings", e, ")", flush=True)
        break

    if outer:
        L = n-h+1
        if L > p0:
            print("outer update would reach central block"); break
        w = Row(m-h,h)
        join = w.joiner(w.cols[L-g:],w.cols[:g])
        new = []
        for a,b,z in states:
            B = b << g
            off = w.red(w.sig(a)+w.Q-w.sig(B))
            for x,y in join(off):
                A1,B1 = a | x << (L-g), B | y
                assert w.sig(A1) == w.sig(B1)
                new.append((A1,B1,z))
        h0 = h
    else:
        L = n-2*p+1
        if n-min(h0,2*p) >= p:
            print("central update would reach outer blocks"); break
        w = Row(m-2*p,p)
        lc = w.cols[L-e:] if e else []
        rc = [w.scale(v,-1) for v in w.cols[:e]]
        lc = lc+[w.scale(v,-2) for v in w.cols[:d]]
        rc = rc+[w.scale(v,2) for v in w.cols[L-d:]]
        join = w.joiner(lc,rc)
        new = []
        for a,b,z in states:
            B,Z = b << e,z << d
            a0 = a & ((1 << L)-1)
            b0 = B >> max(0,2*p-h0)
            off = w.red(w.red(w.sig(a0)+w.sig(b0))+w.scale(w.sig(Z),-2))
            for x,y in join(off):
                emask = (1 << e)-1
                A1 = a | (x & emask) << (L-e)
                B1 = B | (y & emask)
                Z1 = Z | (x >> e) | (y >> e) << (L-d)
                assert w.red(w.sig(A1 & ((1 << L)-1)) +
                             w.sig(B1 >> max(0,2*p-h0))) == w.scale(w.sig(Z1),2)
                new.append((A1,B1,Z1))
        h0, p0 = min(h0,2*p), p

    steps += 1
    if width >= 20 or len(new) != len(states) or steps % 30 == 0:
        print("step", steps, "h0,p0",h0,p0,"mode", "outer" if outer else "joint",
              "width",width,"survivors",len(new),"seconds",round(monotonic()-start,1),
              flush=True)
    states = new
    assert (0,0,0) in states
    del join
print("checkpoint: left [0,%d], center [%d,%d], right [%d,%d]; joint count %d"
      % (n-h0,p0,n-p0,h0,n,len(states)))
if len(states) <= 128:
    print("masks (left,right,center):", [tuple(map(hex,q)) for q in states])
```
