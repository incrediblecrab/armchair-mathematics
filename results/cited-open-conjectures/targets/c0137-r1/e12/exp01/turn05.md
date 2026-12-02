```python
from collections import Counter
from functools import cache
from math import prod
import sympy as s

@cache
def mob(n):
    return int(s.mobius(n))

def even_part(u, primes):
    degree = prod(p - 1 for p in primes)
    c = [1] + [0] * degree
    for d in s.divisors(u):
        if mob(u // d) == 1:
            for i in range(degree, d - 1, -1):
                c[i] -= c[i - d]
        else:
            for i in range(d, degree + 1):
                c[i] += c[i - d]
    h = c[::2]
    assert h[0] == h[-1] == 1 and h == h[::-1]
    return h

def direct_witnesses(h, primes):
    # Newton sums of H, then coefficients of the reversed A_r(H)
    # from the Newton sums at r, 2r, ... . All divisions are exact.
    a = h[::-1]
    sums = [0]
    def extend(n):
        while len(sums) <= n:
            j = len(sums)
            v = j * a[j] if j < len(a) else 0
            v += sum(a[i] * sums[j-i] for i in range(1, min(j, len(a))))
            sums.append(-v)
    out = {}
    for r in primes:
        b = [1]
        for k in range(1, min(32, len(a)-1) + 1):
            extend(r*k)
            v, rem = divmod(-sum(b[k-j] * sums[r*j] for j in range(1, k+1)), k)
            assert rem == 0
            b.append(v)
            diff = (v - a[k]) % (r*r)
            if diff:
                assert diff % r == 0
                out[r] = (k, diff)
                break
    return out

def trace_sign(h, k, b):
    d = len(h)//2
    v = w = 0
    scale = 1
    for j in range(d, 0, -1):
        v, w = h[d+j]*scale + k*v - b*b*w, v
        scale *= b
    z = h[d]*scale + k*v - 2*b*b*w
    return (z > 0) - (z < 0)

all_k, square_k, sizes = Counter(), Counter(), Counter()
five, pending = [], []
max_k, worst, degree_range = 0, [], []
for u in range(3, 30001, 2):
    f = s.factorint(u)
    if len(f) < 4 or max(f.values()) != 1:
        continue
    ps = tuple(sorted(f))
    h = even_part(u, ps)
    w = direct_witnesses(h, (2,) + ps)
    sizes[len(ps)] += 1
    degree_range.append((len(h)-1, u))
    if len(w) != len(ps)+1:
        pending.append((u, sorted(set((2,)+ps)-set(w))))
    if 2 in w:
        square_k[w[2]] += 1
    if len(ps) == 5:
        five.append((u, len(h)-1, w))
    for r, (k, v) in w.items():
        all_k[k] += 1
        if k > max_k:
            max_k, worst = k, []
        if k == max_k:
            worst.append((u, r, k, v))
    if u == 1155:
        print("1155 direct witnesses", w, "trace signs at -30/16,-29/16:",
              [trace_sign(h,k,16) for k in (-30,-29)], flush=True)

print("bases by omega", dict(sizes), "degree extrema (degree,u)",
      min(degree_range), max(degree_range))
print("first nonzero coefficient indices, all primes:", sorted(all_k.items()),
      "total", sum(all_k.values()))
print("r=2 (index,residue):", sorted(square_k.items()))
print("latest first discrepancy:", worst)
print("five-prime cases (u,degH,witnesses):", five)
print("no discrepancy through tested coefficients:", pending)
```
