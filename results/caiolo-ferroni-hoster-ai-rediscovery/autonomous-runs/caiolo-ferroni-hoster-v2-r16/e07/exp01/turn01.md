```python
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction

X = (0, 1, -1)

def bracket(n, x):
    return sum(x**j for j in range(n))

def gauss(n, k, q):
    if k == 0 or k == n:
        return 1
    if n == 3:
        return q*q + q + 1
    assert (n, k) == (2, 1)
    return q + 1

@cache
def augmented(parts, x):
    # Bottom row of D^{-1} in a product of subspace lattices.
    if not parts:
        return 1
    r = sum(d for q, d in parts)
    ans = 0
    for ds in product(*(range(d+1) for q, d in parts)):
        gap = r - sum(ds)
        if gap:
            mult = prod(gauss(d, k, q) for (q, d), k in zip(parts, ds))
            sub = tuple((q, k) for (q, d), k in zip(parts, ds) if k)
            ans -= mult * augmented(sub, x) * (-1)**gap * bracket(gap+1, x)
    return ans

def gamma(vals):
    h0, h1, hm = vals
    assert (h1 - 16*h0 - hm) % 4 == 0
    return (h0, (h1 - 16*h0 - hm)//4, hm)

@cache
def contribution(orders):
    # Rank-five H*=D^{-1}U, grouped by the exact support of the last
    # proper flat. Eliminating the top term replaces U_gap by U_gap-D_gap.
    vals = [0, 0, 0]
    for ds in product((1, 2, 3), repeat=len(orders)):
        r = sum(ds)
        if r > 4:
            continue
        mult = prod(gauss(3, d, q) for q, d in zip(orders, ds))
        parts = tuple(zip(orders, ds))
        for i, x in enumerate(X):
            vals[i] += mult * augmented(parts, x) * (-1)**r * bracket(5-r, x)
    return gamma(vals)

@cache
def correction(q, Q):
    vals = [0, 0, 0]
    for i, j in product(range(4), repeat=2):
        r = i+j
        if r > 4:
            continue
        parts = tuple((s, d) for s, d in ((q, i), (Q, j)) if d)
        mult = gauss(3, i, q)*gauss(3, j, Q)
        for k, x in enumerate(X):
            f = mult*augmented(parts, x)
            if r < 4:
                # Compute D^{-1} at the single new rank-four hyperplane.
                vals[k] -= f * (-1)**(4-r) * bracket(5-r, x)
            else:
                vals[k] -= f
    return gamma(vals)

def base(a, b, q, Q):
    out = [0, 0, 0]
    for i in range(min(4, a)+1):
        for j in range(min(4-i, b)+1):
            c = contribution((q,)*i + (Q,)*j)
            n = comb(a, i)*comb(b, j)
            for k in range(3):
                out[k] += n*c[k]
    return tuple(out)

def run():
    orders = [(2,3), (2,8), (2,64), (2,1024), (2,2**20),
              (3,81), (3,3**12), (7,49), (7,7**8),
              (32,64), (32,2**20), (256,2**20)]
    for q, Q in orders:
        ds = (correction(q,q), correction(q,Q), correction(Q,Q))
        assert ds[1] == tuple(-v for v in base(1,1,q,Q))
        count = 0
        best_num = best_den = best = min_sep = None
        for a,b in product(range(1,7), repeat=2):
            if a+b < 3:
                continue
            g = base(a,b,q,Q)
            for i,j in product(range(comb(a,2)+1), range(a*b+1)):
                A,B,C = (g[h]+i*ds[0][h]+j*ds[1][h] for h in range(3))
                for k in range(comb(b,2)+1):
                    count += 1
                    num, den = B*B, 4*A*C
                    assert min(A,B,C) > 0
                    if best is None or num*best_den < best_num*den:
                        best_num,best_den,best = num,den,(a,b,i,j,k,A,B,C)
                    sep = B-A-C
                    if min_sep is None or sep < min_sep:
                        min_sep = sep
                    if num < den:
                        print("NEGATIVE", q,Q,best, "current", (a,b,i,j,k),
                              (A,B,C), "disc", num-den, flush=True)
                        return
                    A += ds[2][0]
                    B += ds[2][1]
                    C += ds[2][2]
        print("orders", (q,Q), "tested", count, "min B-A-C", min_sep,
              "min ratio", Fraction(best_num,best_den), "at", best, flush=True)
    print("sample baseline and corrections (a,b,q,Q)=(2,2,2,8):",
          base(2,2,2,8), correction(2,2), correction(2,8), correction(8,8))
    print("exact-support triples at order 2:",
          [contribution((2,)*i) for i in range(5)])

run()
```
