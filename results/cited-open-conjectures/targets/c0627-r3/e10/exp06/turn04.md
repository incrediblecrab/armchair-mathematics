```python
from functools import lru_cache
from math import comb
import numpy as np

# Coordinates after (u,v,uv) -> (u-uv,v-uv,uv) on each factor.
# Site a+4*b is (e_a,e_b), with e_0=0. Pack coordinates low digit first.
def vertex(a, j):
    return 0 if a == 0 else 4**(3*j+a-1)

sites = [vertex(s%4,0) + vertex(s//4,1) for s in range(16)]
seed = [g for g in sites for _ in range(2)]
extensions = {
    "origin": [0]*17,
    "one per site then origin": sites+[0],
    "distinct base-four sites": [(1579*j+7) % 4096 for j in range(17)],
}
K = 28
ALL = (1 << 16384)-1

def digits(g):
    return tuple((g >> (2*j)) & 3 for j in range(7))

@lru_cache(None)
def ops(g):
    out = []
    for j,a in enumerate(digits(g)):
        if a:
            z = 4**j
            lo = ((1 << ((4-a)*z))-1)*(ALL//((1 << (4*z))-1))
            out.append((lo, ALL^lo, a*z, (4-a)*z))
    return out

def shift(bits, op):
    for lo,hi,f,b in op:
        bits = ((bits & lo) << f) | ((bits & hi) >> b)
    return bits

def first_witness(gs):
    hist = [[1]+[0]*K]
    for pos,g in enumerate(gs,1):
        p = hist[-1]
        q = p.copy()
        op = ops(g)
        for k in range(1,min(K,pos)+1):
            q[k] |= shift(p[k-1],op)
        hist.append(q)
        if not (q[K] & 1):
            continue
        target,k,w = 0,K,0
        for t in range(pos,0,-1):
            if (hist[t-1][k] >> target) & 1:
                continue
            w |= 1 << (t-1)
            target = sum(((a-b)%4) << (2*j) for j,(a,b) in
                         enumerate(zip(digits(target),digits(gs[t-1]))))
            k -= 1
        assert target == k == 0 and w.bit_count() == K and w.bit_length() == pos
        assert all(sum(digits(gs[i])[j] for i in range(pos) if w >> i & 1)%4 == 0
                   for j in range(7))
        return w
    return None

def exact(gs):
    d = np.zeros((K+1,)+(4,)*7,dtype=np.int64)
    d[(0,)*8] = 1
    for i,g in enumerate(gs):
        k = min(K,i+1)
        d[1:k+1] += np.roll(d[:k],digits(g),axis=(1,2,3,4,5,6,7))
    assert int(d[K].sum()) == comb(len(gs),K)
    return int(d[(K,)+(0,)*7])

def run(name, ext, a, b):
    xy = seed+ext
    marks = (1<<a) | (1<<b)
    U = ((1<<32)-1) ^ marks
    piv, rows = {}, []

    def insert(mask, rhs):
        idx = len(rows)
        row = (mask<<1) | rhs
        rows.append(row)
        tag = 1<<idx
        while row > 1:
            p = row.bit_length()-1
            if p not in piv:
                piv[p] = row,tag
                return 0
            r,t = piv[p]
            row ^= r
            tag ^= t
        assert row == 1
        return tag

    assert not insert(1<<a,0) and not insert(1<<b,1) and not insert(U,0)
    longest = 32
    while True:
        x = 1
        for p,(r,_) in sorted(piv.items()):
            if (r & x).bit_count()%2:
                x |= 1<<p
        assert all((r & x).bit_count()%2 == 0 for r in rows)
        h = x>>1
        gs = [g + 4096*(((marks>>i)&1)+2*((h>>i)&1)) for i,g in enumerate(xy)]
        assert all(sum(digits(g)[j] for g in gs[:32])%4 == 0 for j in range(7))
        w = first_witness(gs)
        if w is None:
            c = exact(gs)
            assert c == 0
            print("COUNTEREXAMPLE:", name, a,b,"high bits",hex(h),"N28",c,flush=True)
            return
        assert w.bit_length() > 32
        if w.bit_length() > longest:
            longest,best,best_h = w.bit_length(),gs,h
        m = (w & marks).bit_count()
        assert m in (0,2)
        conflict = insert(w,1^(m//2))
        if conflict:
            break

    check = 0
    for j,r in enumerate(rows):
        if (conflict>>j)&1:
            check ^= r
            assert j < 3 or (r>>1).bit_length() <= longest
    assert check == 1
    # All contradiction rows use this prefix; best_h avoids the preceding prefix.
    counts = tuple(exact(best[:t]) for t in (longest-1,longest,49))
    assert counts[0] == 0 < counts[1] <= counts[2]
    print(name, "marks",(a,b),"first impossible addition",longest-32,
          "rank incl. 3 fixed rows",len(piv),"XOR certificate rows",conflict.bit_count(),
          "preceding feasible high bits",hex(best_h),"N28(before,at,49)",counts,flush=True)

for name, ext in extensions.items():
    for a,b in [(0,1),(0,2),(0,10)]:
        run(name,ext,a,b)
```
