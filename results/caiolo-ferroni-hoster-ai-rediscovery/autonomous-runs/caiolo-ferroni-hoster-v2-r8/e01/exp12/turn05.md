```python
from math import comb, factorial, gcd
from itertools import accumulate
from time import monotonic
import sympy as sp

def negative_root_certificate(g, q):
    # Bernstein controls, up to a common positive factor, of
    # (1-y)^m Gamma(-q*y/(1-y)), 0 <= y <= 1.
    m = len(g)-1
    a = [c*(-q)**i*factorial(i)*factorial(m-i) for i,c in enumerate(g)]
    content = gcd(*a)
    stack = [([v//content for v in a], 0)]
    roots = deepest = 0
    while stack:
        a, depth = stack.pop()
        deepest = max(deepest, depth)
        signs = [v > 0 for v in a if v]
        var = sum(x != y for x,y in zip(signs, signs[1:]))
        if var <= 1:
            # Descartes on the open interval; parity makes var=1 exact.
            roots += var
            continue
        if depth == 48:
            return None, deepest
        left, right = [], []
        for j in range(m, -1, -1):
            left.append(a[0] << j)
            right.append(a[-1] << j)
            if j:
                a = [x+y for x,y in zip(a,a[1:])]
        if left[-1] == 0:
            roots += 1
        stack.append((left, depth+1))
        stack.append((right[::-1], depth+1))
    return roots, deepest

def search(q, R, first, seconds):
    start = monotonic()
    H, row = [[1]], [1]
    pw = [q**i for i in range(R+1)]
    mu = [q**comb(i,2) for i in range(R+1)]
    binary = q & (q-1) == 0
    maxdepth = 0
    for r in range(1,R+1):
        row = [1]+[row[j-1]+pw[j]*row[j] for j in range(1,r)]+[1]
        # Theorem 4.1, grouped by the penultimate flat of dimension j.
        # Add each multiple of x+...+x^(r-j-1) by endpoint differences.
        diff = [0]*(r+1)
        for j in range(r-1):
            d = r-j
            if binary:
                v, shift = row[j], (q.bit_length()-1)*comb(d,2)
            else:
                v, shift = row[j]*mu[d], 0
            for i,b in enumerate(H[j]):
                c = (v*b) << shift
                diff[i+1] += c
                diff[i+d] -= c
        h = list(accumulate(diff[:-1]))
        h[0] += mu[r]
        H.append(h)
        assert h == h[::-1] and h[0] == mu[r]
        if r < first:
            continue
        g = []
        for k in range((r-1)//2+1):
            g.append(h[k]-sum(c*comb(r-1-2*i,k-i) for i,c in enumerate(g)))
        assert min(g) > 0
        if (q,r) == (2,5):
            assert g == [1024,3872,900]
        n,depth = negative_root_certificate(g,q)
        maxdepth = max(maxdepth,depth)
        if n != len(g)-1:
            z = sp.Symbol("z")
            p = sp.Poly.from_list(g[::-1],z,domain=sp.ZZ).sqf_part()
            D, N = p.degree(), p.count_roots(-sp.oo,0)
            print("Sturm fallback q,r,sf degree,negative roots:", q,r,D,N,flush=True)
            if D != N:
                print("COUNTEREXAMPLE q,r:",q,r,"gamma ascending:",g,flush=True)
                return False
        if monotonic()-start >= seconds:
            break
    print("q",q,"certified consecutive ranks",first,"through",r,
          "last gamma degree",(r-1)//2,"max dyadic depth",maxdepth,
          "elapsed",round(monotonic()-start,1),flush=True)
    return True

start = monotonic()
for q,R,first,budget in [(2,220,5,85),(3,150,31,30),(4,125,31,18),
                         (5,120,31,18),(7,95,31,10),(8,95,31,10),
                         (9,95,31,10)] + [(q,75,31,6) for q in
                         (11,13,16,17,19,23,25,27,29,31,32)]:
    if monotonic()-start > 248 or not search(q,R,first,budget):
        break
```
