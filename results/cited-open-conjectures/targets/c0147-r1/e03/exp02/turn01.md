```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from fractions import Fraction

def cell(shape, i, j, k):
    arm = shape[i] - j
    leg = sum(w >= j for w in shape[i+1:])
    return arm + k*(leg+1), arm + 1 + k*leg

@lru_cache(None)
def strip(outer, inner, k):
    # Macdonald branching: psi_outer/inner = product b_inner/b_outer
    # over old cells in changed rows but not in changed columns.
    assert outer[0] >= inner[0] >= outer[1] >= inner[1]
    cols = {j for u,v in zip(outer, inner) for j in range(v+1, u+1)}
    e = Counter()
    for i,(u,v) in enumerate(zip(outer, inner)):
        if u != v:
            for j in range(1, v+1):
                if j not in cols:
                    a,b = cell(inner,i,j,k)
                    c,d = cell(outer,i,j,k)
                    e[a] += 1
                    e[b] -= 1
                    e[c] -= 1
                    e[d] += 1
    return tuple(sorted((j,h) for j,h in e.items() if h))

def product_series(a, factors):
    # Exact modulo q^len(a); a negative exponent means formal division.
    length = len(a)
    for j,h in factors:
        if j >= length:
            continue
        if h > 0:
            for _ in range(h):
                a[j:] = [x-y for x,y in zip(a[j:], a)]
        else:
            for _ in range(-h):
                if j == 1:
                    a = list(accumulate(a))
                else:
                    for i in range(j,length):
                        a[i] += a[i-j]
    return a

def rectangle(r,k):
    mu = (2*r,r)
    h = Counter(cell(mu,i,j,k)[0]
                for i,u in enumerate(mu) for j in range(1,u+1))
    D = sum((j-1)*v for j,v in h.items())
    h[1] -= 3*r
    unit = [1] + [0]*D
    weights = ((r,r,r), (r+1,r,r-1), (r+2,r-1,r-1),
               (r+1,r+1,r-2), (r+2,r,r-2))
    raw = []
    for x,y,z in weights:
        paths = Counter()
        if z >= 0:
            for a in range(r,2*r+1):
                b = x+y-a
                if 0 <= b <= r and b <= x <= a:
                    nu = (a,b)
                    f = Counter(dict(strip(mu,nu,k)))
                    f.update(dict(strip(nu,(x,0),k)))
                    paths[tuple(sorted((j,v) for j,v in f.items() if v))] += 1
        total = [0]*(D+1)
        for f,m in paths.items():
            term = product_series(unit.copy(),f)
            total = [u+m*v for u,v in zip(total,term)]
        total = product_series(total,h.items())
        assert total == total[::-1], (r,k,x,y,z,"reciprocity")
        raw.append(total)
    A,B,U,V,W = raw
    pos = [a+u+v for a,u,v in zip(A,U,V)]
    C = [p-2*b-w for p,b,w in zip(pos,B,W)]
    if k == 1:
        assert not any(C)
    if r == 1 and k > 1:
        # Independent hook check: q [k] [k-1] [2k].
        factors = Counter((k,k-1,2*k))
        factors[1] -= 3
        assert C == product_series([0,1]+[0]*(D-1),factors.items())
    return D,raw,pos,C

def run():
    ks = (1,2,3,4,5,6,8,12,20)
    totals = Counter()
    best = None
    for r in range(1,17):
        supports = []
        centers = []
        for k in ks:
            D,raw,pos,C = rectangle(r,k)
            totals['pairs'] += 1
            totals['degrees'] += D+1
            totals['positive'] += sum(v>0 for v in C)
            totals['zero'] += C.count(0)
            for d,c in enumerate(C):
                if c < 0:
                    print("NEGATIVE: r,k,d,C; raw order A,B,U,V,W:",
                          r,k,d,c,[v[d] for v in raw],flush=True)
                    return
            nz = [d for d,c in enumerate(C) if c]
            if nz:
                lo,hi = nz[0],nz[-1]
                totals['internal_zeros'] += hi-lo+1-len(nz)
                supports.append((k,lo,C[lo]))
                for d in nz:
                    if d > D//2:
                        break
                    if pos[d] > 0 and (best is None or C[d]*best[1] < best[0]*pos[d]):
                        best = (C[d],pos[d],r,k,d,[v[d] for v in raw])
                if k in (2,8):
                    d = D//2
                    centers.append((k,d,float(Fraction(C[d],pos[d]))))
            if (r,k) == (2,2):
                print("r=2,k=2 full C in ascending degree:",C,flush=True)
        print("r",r,"(k,first degree,first coefficient)",supports,
              "center (k,d,signed/positive)",centers,flush=True)
        strip.cache_clear()
    print("TOTALS",dict(totals))
    print("Smallest strictly positive relative margin: (C,positive sum,r,k,d,raw)",best)

run()
```
