```python
from math import comb
from collections import Counter, defaultdict
from itertools import product

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def kernel(r, s, t, h, k):
    # After removing (1+A)^h (1+B)^k, the terms are homogeneous
    # of degree d. Store the coefficient of A^l B^(d-l) at index l.
    d = k + t - h
    p = Counter()
    for i in range(max(0, h-t), min(r, h)+1):
        for j in range(max(0, k-s), min(i, k)+1):
            w = C(r,i)*C(i,j)*C(s,k-j)*C(t,h-i)
            n = d+i-j
            assert n >= 0
            for u in range(n+1):
                p[j+u] += w*C(n,u)
    return p

def times_binomial(p, n):
    out = Counter()
    for i, w in p.items():
        for j in range(n+1):
            out[i+j] += w*C(n,j)
    return out

def check_slice(v):
    lo, hi = min(v), max(v)
    a = [v.get(i, 0) for i in range(lo, hi+1)]
    assert min(a) > 0, ("gap", lo, a)
    assert all(y*y >= x*z for x,y,z in zip(a,a[1:],a[2:])), ("LC", lo, a)
    m = a.index(max(a))
    assert a[:m+1] == sorted(a[:m+1]) and a[m:] == sorted(a[m:], reverse=True)
    return max(0, len(a)-2)

stats = Counter()
for r,s,t in product(range(7), repeat=3):
    stats["monomials"] += 1
    for h,k in product(range(r+t+1), range(r+s+1)):
        d = k+t-h
        p = kernel(r,s,t,h,k)
        # Independent collapsed expression, clearing negative powers of 1+x.
        f = Counter({l: C(r,l)*C(r+t-l,h-l)*C(s+l,k)
                     for l in range(min(r,h)+1)})
        assert times_binomial(p,max(-d,0)) == times_binomial(f,max(d,0)), (r,s,t,h,k)
        if not p:
            continue
        stats["nonempty_blocks"] += 1
        stats["negative_d_blocks"] += d < 0
        check_slice(p)
        rows, cols = defaultdict(Counter), defaultdict(Counter)
        for l,w in p.items():
            for u,v in product(range(h+1),range(k+1)):
                a, b = l+u-r-t, d-l+v-s
                c = w*C(h,u)*C(k,v)
                rows[b][a] += c
                cols[a][b] += c
        for direction, lines in (("A",rows),("B",cols)):
            for fixed,line in lines.items():
                try:
                    stats["interior_triples"] += check_slice(line)
                except AssertionError as e:
                    print("WITNESS (r,s,t,h,k,C exponent,direction,fixed):",
                          (r,s,t,h,k,h-k-t,direction,fixed), flush=True)
                    raise
                stats["nonzero_AB_slices"] += 1
        if (r,s,t,h,k) == (4,2,1,4,1):
            print("Example: r,s,t=4,2,1; (C,X,Y) exponents=(2,-4,-1);",
                  "B exponent=-5; A slice:", sorted(rows[-5].items()))
print("Exhaustive exact results:", dict(stats))
```
