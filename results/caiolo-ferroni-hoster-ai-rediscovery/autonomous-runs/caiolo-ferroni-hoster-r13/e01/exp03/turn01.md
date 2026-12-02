```python
from itertools import product
from math import comb
from fractions import Fraction
from functools import cache
import numpy as np

def flat_types(d, h, r):
    c = [0 if j == 0 else d if j.bit_count() == 1 else h
         if j.bit_count() == 2 and j != 12 else r for j in range(16)]
    assert all(c[a] + c[b] >= c[a & b] + c[a | b]
               for a, b in product(range(16), repeat=2))
    assert all(c[a] <= c[a | b] for a, b in product(range(16), repeat=2))
    @cache
    def rk(v):
        return min(c[j] + sum(v[i] for i in range(4) if not (j >> i & 1))
                   for j in range(16))
    flats = []
    for v in product(range(d + 1), repeat=4):
        q = rk(v)
        if all(v[i] == d or rk(v[:i] + (v[i]+1,) + v[i+1:]) > q
               for i in range(4)):
            flats.append((q, v))
    return sorted(flats, reverse=True)

def flag_gamma(d, r, flats, sizes):
    # d is a whole-block marker. Actual counts >= d have the same rank as d.
    # A partial flag can be extended to a saturated flag, and its prescribed
    # ranks recover it. The first r-1 atom labels determine a saturated flag.
    L = len(sizes)
    dtype = np.int64 if max(map(sum, sizes))**(r-1) < 2**63 else object
    C = {(i,a,b): np.array([comb(n[i]-a, b-a) for n in sizes], dtype=dtype)
         for i in range(4) for a in range(d) for b in range(a+1,d)}
    done = []
    for q, v in flats:
        if q == r:
            continue
        f = np.zeros((1 << (r-1-q), L), dtype=dtype)
        f[0] = 1
        for p, w, tail in done:
            if p == q or not all(a <= b for a,b in zip(v,w)):
                continue
            count = 1
            for i,(a,b) in enumerate(zip(v,w)):
                if a < b < d:
                    count = count * C[i,a,b]
            first = 1 << (p-q-1)
            f[first::2*first] += tail * count
        done.append((q,v,f))
    assert q == 0 and v == (0,0,0,0)
    beta = f.astype(object)
    for i in range(r-1):
        bit = 1 << i
        for mask in range(1 << (r-1)):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    assert np.all(beta >= 0)
    g = np.zeros((L, (r-1)//2+1), dtype=object)
    full = (1 << (r-1))-1
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[:,s.bit_count()] += beta[full ^ s]
    return g

def discriminant(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def newton_evaluate(A, d, choices):
    for axis, ns in enumerate(choices):
        W = np.array([[comb(n-d,k) for k in range(d)] for n in ns], dtype=object)
        A = np.moveaxis(np.tensordot(W,A,axes=(1,axis)),0,axis)
    return A

def test(d,h,r):
    flats = flat_types(d,h,r)
    m = (r-1)//2
    grid = list(product(range(d,2*d), repeat=4))
    g = flag_gamma(d,r,flats,grid)
    A = g.reshape((d,)*4+(m+1,))
    for ax in range(4):
        A = np.stack([np.take(np.diff(A,n=k,axis=ax),0,axis=ax)
                      for k in range(d)],axis=ax)
    assert np.array_equal(newton_evaluate(A,d,[range(d,2*d)]*4).reshape(g.shape),g)
    print("profile", (d,h,r), "flat types by rank",
          [sum(q==p for q,v in flats) for p in range(r+1)], flush=True)
    examples = [(d,d+1,d+2,d+4),(2*d+1,d,3*d+2,d+1)]
    direct = flag_gamma(d,r,flats,examples)
    for n,row in zip(examples,direct.tolist()):
        assert newton_evaluate(A,d,[[a] for a in n]).reshape(-1).tolist() == row
        print("  direct asymmetric n,G (ascending),disc:",n,row,discriminant(row))
    # In the forward-difference basis all scalar weights prod_i binom(n_i-d,k_i)
    # are nonnegative, and the unshifted (k=0) weight is always one.
    rows = [v for v in A.reshape((-1,m+1)).tolist() if any(v)]
    base = A[0,0,0,0].tolist()
    print("  nonzero Newton vectors",len(rows),"component minima",
          [min(v[j] for v in rows) for j in range(m+1)])
    tests = ({Fraction(a,b) for a in range(1,33) for b in range(1,65)}
             | {Fraction(1,b) for b in range(65,513)})
    def probe(t,s):
        u,v = t.numerator,t.denominator
        weights = [s*(-u)**j*v**(m-j) for j in range(m+1)]
        def val(row):
            return sum(x*y for x,y in zip(row,weights))
        if val(base) <= 0:
            return None
        low = min(map(val,rows))
        return (low,val(base)) if low >= 0 else None
    tests = sorted(tests,key=lambda t:(t.numerator+t.denominator,t))
    neg = [(t,bnd) for t in tests if (bnd:=probe(t,-1)) is not None]
    pos = ([(t,bnd) for t in tests if (bnd:=probe(t,+1)) is not None]
           if m == 3 else [])
    separators = (neg[:1] if m==2 else
                  next(([u,v] for u in neg for v in pos if u[0]<v[0]),[]))
    print("  common sign certificate (positive magnitude t for G(-t), "
          "(minimum signed cleared value, base signed cleared value)):",
          separators, flush=True)
    ns = sorted({d,d+1,d+2,d+4,2*d+3,23,71,997,10**5,10**9})
    B = newton_evaluate(A,d,[ns]*4)
    lowest = None
    for n,row in zip(product(ns,repeat=4),B.reshape((-1,m+1)).tolist()):
        delta = discriminant(row)
        if delta < 0:
            checked = flag_gamma(d,r,flats,[n])[0].tolist()
            assert checked == row
            print("  NEGATIVE DISCRIMINANT: n,G,disc",n,row,delta,flush=True)
            return True
        if lowest is None or delta < lowest[0]:
            lowest = delta,n,row
    print("  asymmetric sweep:",len(ns)**4,"tuples; smallest raw disc, n, G:",lowest,flush=True)
    return False

for profile in [(3,5,6),(4,6,8),(4,5,6)]:
    if test(*profile):
        break
```
