```python
from itertools import product
from functools import cache, lru_cache
from collections import Counter

def exhaustive_q4():
    q = 4
    full = (1 << (q*q)) - 1
    corners = ((0,0), (1,0), (0,1), (1,1))

    @cache
    def points(mask):
        return tuple(i for i in range(q*q) if mask >> i & 1)

    @lru_cache(32768)
    def add(A, B):
        if not A or not B:
            return 0
        if A.bit_count() + B.bit_count() > q*q:
            return full
        out = 0
        for i in points(A):
            x, y = divmod(i, q)
            for j in points(B):
                u, v = divmod(j, q)
                out |= 1 << (((x+u) % q)*q + (y+v) % q)
        return out

    @lru_cache(16384)
    def mul(A, B):
        C = [0]*(len(A)+len(B)-1)
        for i, a in enumerate(A):
            for j, b in enumerate(B):
                if a and b and C[i+j] != full:
                    C[i+j] |= add(a, b)
        return tuple(C)

    @cache
    def power(T, f):
        return (1,) if not f else mul(power(T, f-1), T)

    data = [[] for _ in corners]
    for miss in range(4):
        pts = corners[:miss] + corners[miss+1:]
        for caps in product(range(q), repeat=3):
            T = [0, 0, 0]
            for z in product(*(range(c+1) for c in caps)):
                d, rem = divmod(sum(z), q)
                if rem:
                    continue
                x, y = (sum(n*p[j] for n, p in zip(z, pts)) % q for j in (0,1))
                T[d] |= 1 << (x*q+y)
            data[miss].append((3*(q-1)-sum(caps), tuple(T), caps))

    for m in range(4, 9):
        D = 3*(q-1)*m - (2*q-1)*(m+1)
        hist = Counter()
        for f0 in range(1, m+1):
            for f1 in range(m-f0+1):
                for f2 in range(m-f0-f1+1):
                    fs = (f0, f1, f2, m-f0-f1-f2)
                    opts = [
                        [(f*delta, power(T, f), cap) for delta,T,cap in data[j]
                         if f*delta <= D] if f else [(0,(1,),None)]
                        for j,f in enumerate(fs)
                    ]
                    last = {}
                    for delta,B,cap in opts[3]:
                        last.setdefault(delta, []).append((B,cap))

                    def visit(j, left, A, caps):
                        if j == 3:
                            for B,cap in last.get(left, ()):
                                mask = mul(A,B)[m+1]
                                hist[mask.bit_count()] += 1
                                if not (mask & 1):
                                    raise AssertionError(("candidate", q,m,fs,caps+(cap,),mask))
                            return
                        for delta,B,cap in opts[j]:
                            if delta <= left:
                                visit(j+1, left-delta, mul(A,B), caps+(cap,))
                    visit(0, D, (1,), ())
        print("q,m", q,m, "target payload support size -> profiles",
              sorted(hist.items()), flush=True)

exhaustive_q4()

# Can a local square-coverage certificate explain the convolution results
# for arbitrary m? Use the corner opposite the puncture as origin, with
# the other corners on signed coordinate axes. At fixed t, row h of the
# payload table is exactly the integer interval [lo[h], hi[h]].
for q in (4,8,16,32,64):
    tested = 0
    tight = [0,0]
    for a,b,c in product(range(q), repeat=3):
        n = a+b+c
        if n < 2*q:
            continue
        tested += 1
        u = n-(2*q-1)
        for j,t in enumerate((q,2*q)):
            w = (u+1)//2 - j
            lo = [max(0,t-a-h) for h in range(b+1)]
            hi = [min(c,t-h) for h in range(b+1)]
            # Both interval endpoints decrease weakly as h increases.
            def has_square(s):
                return any(hi[h+s]-lo[h] >= s for h in range(b-s+1))
            if not has_square(w):
                raise AssertionError(("local bound failed", q,(a,b,c),t,w))
            tight[j] += not has_square(w+1)
    print("q", q, "heavy triples", tested, "square bound failures", 0,
          "tight at q,2q", tight, flush=True)
```
