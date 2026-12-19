```python
from collections import Counter
from itertools import product

def cells(shape):
    return [(i, j, r-j, sum(s >= j for s in shape[i:]))
            for i, r in enumerate(shape, 1) for j in range(1, r+1)]

def degree(shape, k):
    return sum(arm + k*(leg+1) - 1 for _, _, arm, leg in cells(shape))

def expand(factors, shift, D):
    # q^shift * product [m]_q^factors[m], exactly through degree D.
    ex = factors.copy()
    ex[1] -= sum(factors.values())
    p = [0]*(D+1)
    if shift > D:
        return p
    p[shift] = 1
    for m, v in ex.items():
        assert m > 0
        for _ in range(max(v, 0)):
            for d in range(D, shift+m-1, -1):
                p[d] -= p[d-m]
        for _ in range(max(-v, 0)):
            for d in range(shift+m, D+1):
                p[d] += p[d-m]
    return p

def strip_column(tau, nu, k):
    if nu[0] > k:
        return None
    changed = {j for j in range(1, tau[0]+1)
               if sum(r >= j for r in tau) != sum(r >= j for r in nu)}
    f = Counter()
    # H_tau/H_nu times the monic one-variable branching weight:
    # in unchanged columns the b_nu/b_tau correction swaps H for H'.
    for shape, sign in ((tau, 1), (nu, -1)):
        for i, j, arm, leg in cells(shape):
            m = arm + (k*(leg+1) if j in changed else 1+k*leg)
            f[m] += sign
    for i, j, _, _ in cells(nu):
        f[k*i-j+1] += 1
    return f, sum(r*(r-1)//2 for r in nu)

def reduced(b, k):
    tau = (b, 2, 2, 1)
    D = degree(tau, k)
    cap = D+10
    p = [0]*(cap+1)
    for r, v, w in product(range(2, min(b, 4)+1), (1, 2), (0, 1)):
        nu = tuple(x for x in (r, 2, v, w) if x)
        h = sum(nu)
        if h > 7:
            continue
        term = strip_column(tau, nu, k)
        if term is not None:
            f, shift = term
            assert sum(f.values()) == sum(tau)
            u = expand(f, shift, cap)
            sign = (-1)**(7-h)
            p = [x+sign*y for x, y in zip(p, u)]
    assert not any(p[D+1:])
    p = p[:D+1]
    assert p == p[::-1], (b, k, "reciprocity")
    if k <= 2:
        assert not any(p), (b, k, "zero boundary")
    if k == 3:
        expected = Counter([b+9, b+5, b-2, 2, 3, 5, 6, 9, *range(3, b)])
        assert p == expand(expected, 5, D), (b, "k=3 product")
    return p

def first_row(a, b, k):
    return [arm+k*(leg+1) for i, j, arm, leg in cells((a,b,2,2,1)) if i == 1]

def full(p, a, b, k):
    for m in first_row(a, b, k):
        prefix = [0]
        for x in p:
            prefix.append(prefix[-1]+x)
        n = len(p)
        p = [prefix[min(d+1,n)]-prefix[max(0,d-m+1)]
             for d in range(n+m-1)]
    return p

cases = sorted(set(product(range(4, 25), range(1, 21))) |
               set(product((32, 48, 64), (2, 3, 4, 5, 8, 16, 32))))
profiles = Counter()
tested_degrees = interior_zeros = 0
first_negative = None
for b, k in cases:
    p = reduced(b, k)
    nz = [d for d, v in enumerate(p) if v]
    if not nz:
        profiles[k, "zero"] += 1
        continue
    lo, hi = nz[0], nz[-1]
    tested_degrees += hi-lo+1
    interior_zeros += hi-lo+1-len(nz)
    profiles[k, (lo, p[lo])] += 1
    if min(p) < 0:
        u = full(p, b, b, k)
        if min(u) < 0 and first_negative is None:
            d = next(i for i, v in enumerate(u) if v < 0)
            first_negative = (b, b, k, d, u[d])
        print("negative reduced coefficient:", b, k, min(p), "full minimum:", min(u))
    if (b,k) in {(4,4), (5,4), (8,5), (24,20), (64,4)}:
        print("reduced b,k, support, first six, value at 1:",
              b,k,(lo,hi),p[lo:lo+6],sum(p))
    if b in (4,5) and k in (3,4):
        for a in range(6,9):
            u = full(p,a,b,k)
            nonzero = [i for i,v in enumerate(u) if v]
            print("full a,b,k, support, least supported coefficient, value at 1:",
                  a,b,k,(nonzero[0],nonzero[-1]),min(u[i] for i in nonzero),sum(u))
print("parameter pairs:", len(cases), "supported-interval degrees:", tested_degrees,
      "interior zeros:", interior_zeros, "first full negative:", first_negative)
print("counts by (k, (initial degree, initial coefficient)):", sorted(profiles.items()))
```
