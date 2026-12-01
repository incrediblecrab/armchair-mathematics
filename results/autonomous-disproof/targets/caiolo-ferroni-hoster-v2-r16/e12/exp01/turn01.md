```python
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, prod
import numpy as np

def sweep(q):
    dims = range(5)
    supports = range(1, 32)
    pts = [(q**d - 1)//(q - 1) for d in range(6)]
    fac = [prod(pts[1:d+1]) for d in range(6)]
    N, h, k = fac[5], pts[4], q**4
    mu = [(-1)**d * q**comb(d, 2) for d in range(6)]

    # W[I] as a sum over a uniformly chosen complete flag. Each index m
    # permits precisely the layers in m (layer = last nonzero coordinate).
    W = [[0]*32 for _ in range(5)]
    for s in range(16):
        cuts = [0] + [i+1 for i in range(4) if s >> i & 1] + [5]
        gaps = list(zip(cuts, cuts[1:]))
        for inter in product(*(range(l, r+1) for l, r in gaps)):
            m, ref, mob = 0, 1, (-1)**s.bit_count()
            for (l, r), u in zip(gaps, inter):
                m |= (1 << u) - (1 << l)
                ref *= fac[u-l]*fac[r-u]
                mob *= mu[r-u]
            assert N % ref == 0
            for wi, I in zip(W, (0, 1, 2, 4, 5)):
                if I & s == I:
                    wi[m] += mob*(N//ref)
    A, W1, W2, W3, W13 = W
    B = [v+w+y-3*z for z,v,w,y in zip(A,W1,W2,W3)]
    C = [v-w-y+z for z,w,y,v in zip(A,W1,W3,W13)]
    # Ordered pair weights for B^2, 4AC, W1 W3, A W13.
    weights = [[(B[i]*B[j], 4*A[i]*C[j], W1[i]*W3[j], A[i]*W13[j])
                for j in range(32)] for i in range(32)]

    def layers(order):
        layer = [0]*5
        for t in supports:
            u = max(i for i in dims if t & (1 << order[i]))
            layer[u] |= 1 << (t-1)
        return [sum(layer[i] for i in dims if m >> i & 1) for m in range(32)]

    left = layers(tuple(dims))
    family = defaultdict(lambda: [0]*4)
    for p in permutations(dims):
        right = layers(p)
        w = q**sum(p[i] > p[j] for i in dims for j in range(i+1, 5))
        for i, li in enumerate(left):
            for j, rj in enumerate(right):
                dest = family[li & rj]
                for z, coeff in enumerate(weights[i][j]):
                    dest[z] += w*coeff

    # A row gives point counts of exact support t inside each normal's
    # hyperplane. This character-sum formula works in GF(4) as well.
    inside = []
    sizes = [(q-1)**(t.bit_count()-1) for t in supports]
    for t in supports:
        row = []
        for s in supports:
            e = (s & t).bit_count()
            num = (q-1)**(t.bit_count()-e)*((q-1)**e + (q-1)*(-1)**e)
            assert num % (q*(q-1)) == 0
            row.append(num//(q*(q-1)))
        inside.append(row)
    normal_weights = sizes
    assert sum(normal_weights) == pts[5]
    assert all(sum(col) == h for col in zip(*inside))

    H = [np.zeros((h+1,k+1), dtype=object) for _ in range(4)]
    for mask, coeffs in family.items():
        if not any(coeffs):
            continue
        ii = [i for i in range(31) if mask >> i & 1]
        total = sum(sizes[i] for i in ii)
        counts = defaultdict(int)
        for j, w in enumerate(normal_weights):
            counts[sum(inside[i][j] for i in ii)] += w
        for u, w in counts.items():
            for mat, coeff in zip(H, coeffs):
                mat[u, total-u] += w*coeff

    # Binomial transform: entries are totals over the stratum, times a
    # common denominator N * number of ambient hyperplanes.
    def pascal(n):
        return np.array([[comb(i,j) for j in range(n+1)] for i in range(n+1)],
                        dtype=object)
    ph, pk = pascal(h), pascal(k)
    denom = N * pts[5]
    moments = [ph.T @ mat @ pk for mat in H]
    rows = []
    nonpositive = [0,0]
    negative = [[],[]]
    for a in range(h+1):
        for b in range(k+1):
            v = [M[a,b] for M in moments]
            assert all(x % denom == 0 for x in v)
            d1,d0,f1,f0 = (x//denom for x in v)
            if b == 0 or a+b < 5:
                assert not any(v)
                continue
            assert d0 > 0 and f0 > 0
            if a+b == 5:
                bases = prod(h-pts[i] for i in range(a))*k
                bases *= prod(k-q**(a+j-1) for j in range(1,b))
                bases //= factorial(a)*factorial(b)
                assert (d1-d0, f1-f0) == (420*bases, 20*bases)
            for i,slack in enumerate((d1-d0, f1-f0)):
                nonpositive[i] += (slack <= 0)
                if slack < 0:
                    negative[i].append((a,b))
            rows.append((a,b,Fraction(d1,d0),Fraction(f1,f0)))
    # Full geometry: compute each W independently by splitting its ranks.
    def full(cuts):
        gaps = [b-a for a,b in zip(cuts,cuts[1:])]
        return (N//prod(fac[g] for g in gaps))*prod(abs(mu[g]) for g in gaps)
    v = [full(cuts) for cuts in ([0,5],[0,1,5],[0,2,5],[0,3,5],[0,1,3,5])]
    assert [wi[31] for wi in W] == v
    Z,V,X,Y,R = v
    assert [M[h,k]//denom for M in moments] == [
        (V+X+Y-3*Z)**2, 4*Z*(R-V-Y+Z), V*Y, Z*R]
    print("q, stratum sizes, feasible strata:", q, (h,k), len(rows))
    print("nonpositive means (disc,flag):", nonpositive, "negative strata:",
          [x[:16] for x in negative])
    for j,label in [(2,"discriminant"),(3,"flag")]:
        order = sorted(rows,key=lambda row:row[j])
        for name,subset in [("all",order),
                            ("both densities interior",
                             [r for r in order if 0 < r[0] < h and 0 < r[1] < k])]:
            a,b,_,_ = subset[0]
            print(label,name,"lowest (a,b,ratio of moments):",
                  [(r[0],r[1],str(r[j])) for r in subset[:3]])
            lhs,rhs = (0,1) if j==2 else (2,3)
            print("  exact unconditional mean slack at", (a,b),
                  Fraction(moments[lhs][a,b]-moments[rhs][a,b],
                           denom*comb(h,a)*comb(k,b)))
    print("full W:",v,flush=True)

for q in (3,4):
    sweep(q)
```
