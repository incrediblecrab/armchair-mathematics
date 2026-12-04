```python
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
from operator import sub
from sympy import factorint

# Find every class whose minimum length gap for m >= 5 is at most 16.
T = 16

@lru_cache(None)
def factors(n):
    return tuple((int(p), int(e)) for p, e in factorint(n).items())

def benchmark_steps(m):
    b = 3*m - (2 if m % 2 else 1)
    return (b*b - 1)//24

def test(u, v, s, q):
    f = Counter({2: 2})
    for z in (u, v, u-v, u+v):
        f.update(dict(factors(z)))
    assert gcd(s, q) == 1 and prod(p**e for p, e in f.items()) == q
    R, h = [0], 1
    for p, e in sorted(f.items()):
        d = p**e
        local = {s % d, -s % d}
        if p == 2:
            assert e >= 3
            local |= {(r+d//2) % d for r in local}
        inv = pow(h, -1, d)
        R = [r + h*(((t-r)*inv) % d) for r in R for t in local]
        h *= d
    R.sort()
    H = len(R)
    assert h == q and H == 2**(len(f)+1)
    assert 8*q > 3*H*H

    # For kH < m <= (k+1)H, endpoint roots differ by at least kq.
    # Hence their span in steps is >= k^2 q, while benchmark_steps(m)
    # is < 3*((k+1)*H)^2/8. After division by k^2 the required RHS
    # decreases, so this single integer comparison certifies the tail.
    J = 1
    while 8*q*J*J <= 3*((J+1)*H)**2 + 8*T:
        J += 1

    # It suffices to start at roots in the first period: shifting both
    # endpoints up by q increases their squared difference.
    V0 = [r*r//q for r in R]
    V = V0.copy()
    for j in range(1, J+1):
        V.extend(a + 2*j*r + j*j*q for a, r in zip(V0, R))
    spans = {}
    def minsteps(m):
        if m not in spans:
            spans[m] = min(map(sub, V[m-1:m-1+H], V0))
        return spans[m]

    best = None
    todo = [(5, J*H)]
    while todo:
        lo, hi = todo.pop()
        span = minsteps(lo)
        # Both the minimum span and the benchmark are nondecreasing.
        if span > benchmark_steps(hi) + T:
            continue
        if lo != hi:
            mid = (lo+hi)//2
            todo.extend(((lo, mid), (mid+1, hi)))
            continue
        m = lo
        i = next(i for i in range(H) if V[i+m-1]-V[i] == span)
        j, k = divmod(i+m-1, H)
        x, y = R[i], j*q+R[k]
        gap = span - benchmark_steps(m)
        assert y*y-x*x == span*q
        row = (gap, m, span+1, x, y, q, s*s % q, u, v)
        if best is None or row < best:
            best = row
    return best, H, J

pairs = {(u, v) for u in range(2, 513) for v in range(1, u)
         if (u-v) % 2 and gcd(u, v) == 1}
pairs.update((u, 2) for u in range(3, 20002, 2))
pell = {}
w, v = 1, 1
for t in range(2, 31):
    w, v = w + 2*v, w + v
    pell[w+v, v] = t
pairs.update(pell)

seen, near = set(), []
maxH = maxJ = maxq = 0
for u, v in sorted(pairs):
    s = abs(u*u-2*u*v-v*v)
    q = 4*u*v*(u-v)*(u+v)
    key = (q, s*s % q)
    if q <= 24 or key in seen:
        continue
    seen.add(key)
    row, H, J = test(u, v, s, q)
    maxH, maxJ, maxq = max(maxH, H), max(maxJ, J), max(maxq, q)
    if row is not None:
        near.append(row)
        if row[0] < 0:
            gap, m, length, x, y = row[:5]
            N = max(6, length)
            b = isqrt(1+24*(N-1))
            bm = (b+5)//6 + (b+1)//6
            assert m > bm and y*y <= x*x+(N-1)*q
            print("STRICT: N,q,a,hits-at-least,benchmark =", N, q, x*x, m, bm,
                  flush=True)
    if (u, v) in pell and pell[u, v] in (2, 10, 20, 30):
        print("Pell t,q,H,min_gap_if_at_most_16:", pell[u, v], q, H,
              None if row is None else row[0], flush=True)

print("distinct classes, max q, max roots/period, max tail cutoff J:",
      len(seen), maxq, maxH, maxJ)
print("class-minimum gap histogram up to 16:", sorted(Counter(r[0] for r in near).items()))
print("gap,m,length,first_root,last_root,q,residue,u,v:")
for row in sorted(near):
    print(row)
```
