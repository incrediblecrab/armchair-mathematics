```python
from itertools import permutations
from collections import Counter
import numpy as np
import time

L = (0, 1, 3)
N = 63
U = (1 << N) - 1
bit = [[np.uint64(1 << next(k for k in range(N) if k % 7 == i and k % 9 == h))
        for h in range(9)] for i in range(7)]
lines = [[tuple((i+s*j) % 7 for j in L) for i in range(7)] for s in (1, -1)]

def exact_weights(F, a, b, d):
    D = [k for k in range(N) if k % 9 in F or
         (k % 9 == a and k % 7 in L) or (k % 9 == b and (d-k) % 7 in L)]
    assert len(D) == 27
    w = {U: 1}
    for x in D:
        p = sum(1 << ((x-z) % N) for z in D)
        v = w.copy()
        for m,c in w.items():
            t = m & p
            v[t] = v.get(t, 0) + c
        w = v
    assert sum(w.values()) == 1 << 27
    allw = {}
    for m,c in w.items():
        if m not in allw:
            t = m
            while t not in allw:
                allw[t] = c
                t = ((t << 1) & U) | (t >> 62)
            assert t == m
        assert allw[m] == c
    assert sum(m.bit_count()*c for m,c in allw.items()) == 63*(1 << 27)
    return w[1], np.fromiter(allw, np.uint64), np.fromiter(allw.values(), np.int64)

def pool(sites, ls):
    return np.logical_or.reduce([sites[i] & sites[j] & sites[k] for i,j,k in ls])

def test(F, a, b, d):
    private, M, A = exact_weights(F, a, b, d)
    opts, singles = [], []
    for row in bit:
        v = [(M & z) != 0 for z in row]
        opts.append([(v[c]&v[c+3]) | (v[c]&v[c+6]) | (v[c+3]&v[c+6]) for c in range(3)])
        singles.append(np.logical_or.reduce(v))
    active = [np.logical_or.reduce(row) for row in opts]
    any3 = sum(v.astype(np.int8) for v in active) >= 3
    outside = (M & np.uint64(1)) == 0
    data = []
    for ls in lines:
        p = pool(active, ls)
        sample = pool([r[i % 3] for i,r in enumerate(opts)], ls)
        relaxed = pool(singles, ls)
        data.append(tuple(map(int,(A[p].sum(), A[p & outside].sum(),
                                   A[sample & outside].sum(), A[relaxed].sum()))))
    return private, int(A[any3].sum()), data, len(M)

start = time.monotonic()
for F in ((0,1,3), (0,3,6)):
    other = sorted(set(range(9))-set(F))
    pending = {(a,b,d) for a,b in permutations(other,2) for d in range(7)}
    aff = [(u,v) for u in (1,2,4,5,7,8) for v in range(9)
           if {(u*y+v)%9 for y in F} == set(F)]
    reps = []
    while pending:
        a,b,d = min(pending)
        # 2x+1 fixes L and sends displacement d to 2d+2;
        # -x+d swaps the exceptional rows and exchanges the two line orientations.
        ds = {d,(2*d+2)%7,(4*d+6)%7}
        orb = {((u*x+v)%9,(u*y+v)%9,e) for u,v in aff
               for x,y in ((a,b),(b,a)) for e in ds}
        assert orb <= pending
        pending -= orb
        reps.append((a,b,d,len(orb)))
    print("full",F,"representatives",len(reps),"raw",sum(z[-1] for z in reps),flush=True)
    records = []
    for a,b,d,mult in reps:
        q, any3, data, nm = test(F,a,b,d)
        records.append((a,b,d,mult,q,any3,data,nm))
        if len(records) == 1:
            print("first: a,b,d,mult,private,any3,(all,out,sample_out,optional_single_all) by sign,masks",
                  records[-1],flush=True)
    for name,get in (
        ("all-line",lambda r:max(v[0] for v in r[6])),
        ("outside-line",lambda r:max(v[1] for v in r[6])),
        ("all-any-three-sites",lambda r:r[5]),
        ("optional-single-all-line",lambda r:max(v[3] for v in r[6]))):
        worst = min(records,key=lambda r:r[4]-get(r))
        print(name,"excluded raw by private",
              sum(r[3] for r in records if get(r)<=r[4]),
              "range", (min(map(get,records)),max(map(get,records))),
              "min(private-bound)",worst[4]-get(worst),
              "at",worst[:3],"private",worst[4],"bound",get(worst),flush=True)
    print("private range",min(r[4] for r in records),max(r[4] for r in records),
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
