```python
from math import comb
from functools import lru_cache
from collections import Counter
import itertools, numpy as np, tempfile, os, pickle

out = tempfile.mkdtemp(prefix="seven_red_profiles_")
print("profile directory:", out, flush=True)

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def partitions(n, cap):
    if not n:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

@lru_cache(None)
def finite(rem, cap):
    if cap < 3:
        return ((2,)*rem,) if cap == 2 or not rem else ()
    w = C(cap, 2)
    return tuple((cap,)*i + p for i in range(rem//w+1)
                 for p in finite(rem-i*w, cap-1))

def half(n, opp):
    for d in partitions(n, min(n-1, opp-2)):
        pairs = C(n, 2) - sum(C(k, 2) for k in d)
        # A finite k-fold crossing uses k directions. A same-color line
        # outside it meets at least k-1 of its lines, at distinct points,
        # and needs two additional opposite-color lines at its own witness.
        # An entire pencil cannot supply opp distinct witness vertices.
        for f in finite(pairs, min(n-1, len(d), opp-1)):
            if len(f) < opp or sum(f) > n*(opp-2):
                continue
            yield d, f

def run(a, b):
    queries = [(r,s,h) for r in range(a+1) for s in range(b+1)
               for h in (0,1) if r+s+h >= 2]
    queries.sort(key=lambda q: (-(q[0]+q[1]), -q[2]))
    total = np.array([3*C(a,r)*C(b,s) for r,s,h in queries], dtype=np.int64)

    @lru_cache(None)
    def weight(i,j,e):
        row = []
        for r,s,h in queries:
            n = r+s+h
            val = 0
            for u in range(max(0,r-a+i), min(i,r)+1):
                ru = C(i,u)*C(a-i,r-u)
                for v in range(max(0,s-b+j), min(j,s)+1):
                    bv = C(j,v)*C(b-j,s-v)
                    k = u+v+h*e
                    if k >= 2:
                        val += ru*bv*(3-k+n*(k==n))
            row.append(val)
        return np.array(row, dtype=np.int64)

    ordinary = weight(1,1,0)
    def table(n, opp, red):
        ps = list(half(n, opp))
        def w(k,l,e):
            return weight(k,l,e) if red else weight(l,k,e)
        keys = sorted({(k,1) for d,f in ps for k in d} |
                      {(k,0) for d,f in ps for k in f})
        W = np.array([w(k,0,1) if e else w(k,1,0)-k*ordinary
                      for k,e in keys])
        keyidx = {key:i for i,key in enumerate(keys)}
        mono = [i for i,(r,s,h) in enumerate(queries) if (s if red else r)==0]
        allrows, good = [], []
        for pos in range(0,len(ps),2048):
            part = ps[pos:pos+2048]
            X = np.zeros((len(part),len(keys)), dtype=np.int64)
            for i,(d,f) in enumerate(part):
                for k,v in Counter(d).items(): X[i,keyidx[k,1]] = v
                for k,v in Counter(f).items(): X[i,keyidx[k,0]] = v
            rows = X @ W
            ok = np.all(rows[:,mono] >= total[mono], axis=1)
            good.extend(p for p,flag in zip(part,ok) if flag)
            allrows.append(rows[ok])
        return good, np.concatenate(allrows), len(ps)

    R, Rw, nr = table(a,b,True)
    B, Bw, nb = table(b,a,False)
    rhs = total - a*b*ordinary
    used = np.array([sum(f) for d,f in B], dtype=np.int64)
    both = [i for i,(r,s,h) in enumerate(queries) if r and s]
    packed = []
    count = before = 0
    example = None
    for i,(d,f) in enumerate(R):
        ix = np.flatnonzero(used <= a*b-sum(f))
        before += len(ix)
        need = rhs-Rw[i]
        for j in both:
            if not len(ix): break
            ix = ix[Bw[ix,j] >= need[j]]
        count += len(ix)
        if len(ix) and example is None:
            example = R[i], B[ix[0]], a*b-sum(f)-int(used[ix[0]])
        packed.append(ix.astype(np.int32))
    with open(os.path.join(out, f"b{b}.pkl"),"wb") as file:
        pickle.dump((R,B,packed),file,protocol=5)
    print("b",b,"raw half-profiles",(nr,nb),"monochrome survivors",(len(R),len(B)),
          "pairs before mixed Melchior",before,"after",count,
          "first (red,blue,ordinary)",example,flush=True)

for b in range(7,15):
    run(7,b)
```
