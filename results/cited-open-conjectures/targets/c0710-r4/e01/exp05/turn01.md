```python
from math import gcd, isqrt

H = 2_000_000
ks = range(6, 41)

def pm(j):
    return j * (3*j - 1) // 2

def pp(j):
    return j * (3*j + 1) // 2

def square(x):
    return isqrt(x)**2 == x

def window(a, q, N):
    return [i for i in range(N) if square(a + i*q)]

tails = {k: (pm(k),) + tuple(i for j in range(k-3, k)
                              for i in (pm(j), pp(j))) for k in ks}
for k in ks:
    assert len(set((0, 1, 2) + tails[k])) == 10
    assert len(window(1, 24, pp(k))) == 2*k
print("k=6 benchmark indices:", window(1, 24, pp(6)))

# With u^2=2w^2-v^2, the positive legs (u+v)/2 and (u-v)/2
# form a primitive Pythagorean triple of hypotenuse w.
# Conversely v is the absolute difference of its legs, so each
# primitive triple supplies exactly one pair, without choosing an order.
counts = {k: [0]*7 for k in ks}
tested = skipped = 0
for m in range(2, isqrt(H-1) + 1):
    hi = min(m-1, isqrt(H-m*m))
    for n in range(1 + m%2, hi+1, 2):
        if gcd(m, n) != 1:
            continue
        w = m*m + n*n
        v = abs(m*m - n*n - 2*m*n)
        a = v*v
        q = w*w - a
        assert 0 < v < w and gcd(v,w) == 1
        assert all(square(a+i*q) for i in (0,1,2))
        if q == 24*a:
            skipped += 1
            continue
        tested += 1
        for k, tail in tails.items():
            for t, i in enumerate(tail):
                if not square(a+i*q):
                    break
                counts[k][t] += 1
            else:
                inds = window(a, q, pp(k))
                print("RETAINED k,w,v,N,a,q,count,excess,indices:",
                      k,w,v,pp(k),a,q,len(inds),len(inds)-2*k,inds, flush=True)

print("inclusive w bound, nonbenchmark three-square pairs, benchmark pairs skipped:",
      H, tested, skipped)
print("k, N, successive survivors after P_k^- then the three earlier pairs:")
for k in ks:
    print(k, pp(k), *counts[k])
```
