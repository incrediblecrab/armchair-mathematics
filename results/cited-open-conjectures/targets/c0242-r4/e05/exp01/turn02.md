```python
from bisect import bisect_left
from collections import Counter
from math import isqrt
from time import monotonic
import numpy as np

Q = 1 << 56
TARGET = Q // 2

def rounded(h):
    # Approximate Q*C(2h,h-r)/C(2h,h), with absolute error strictly <1.
    # Each recurrence step adds <1 unit of error at the internal precision.
    g = 1 << (h.bit_length() + 2)
    a = Q * g
    w = []
    for r in range(1, h + 1):
        a = a * (h - r + 1) // (h + r)
        v = (a + g//2) // g
        if not v:
            break
        w.append(v)
    return w

def upper_residuals(W, k, err):
    # Choose the largest two of k summands, padding with zero as needed.
    # W is decreasing and contains zero. Reused indices only relax the sieve.
    A = W[k*W >= TARGET-err]
    residuals = []
    for s in (-1, 1):
        r = (TARGET-s*A)[:, None]
        good = (W <= A[:, None]) & ((k-1)*W + err >= np.abs(r))
        for t in (-1, 1):
            residuals.append(np.abs(r-t*W)[good])
    return np.concatenate(residuals)

def near(keys, sorted_values, err):
    if not len(keys):
        return False
    j = np.searchsorted(sorted_values, keys-err)
    ok = j < len(sorted_values)
    return bool(np.any(sorted_values[j[ok]] <= keys[ok]+err))

def screen(h, primepower, stats):
    w = rounded(h)
    W = np.array(w + [0], dtype=np.int64)
    # If P=p^a exactly divides h, every 0<r<P has
    # v_p(C(2h,h-r)/C(2h,h)) = a-v_p(r)>0. Their signed sum cannot be 1/2.
    # Thus one of four terms is at most the weight at offset P.
    if primepower > 3*isqrt(h):
        cap = w[primepower-1] if primepower <= len(w) else 0
        if not near(upper_residuals(W, 3, cap+4), W[::-1], cap+4):
            stats["excluded by forced offset + triple"] += 1
            return False
    # If three terms cannot come within the weight of the first omitted
    # offset, every exact four-term representation is inside the retained band.
    cutoff = min(len(w), 4*isqrt(h)+1)
    if cutoff < len(w):
        err = w[cutoff]+4
        if not near(upper_residuals(W, 3, err), W[::-1], err):
            W = np.array(w[:cutoff] + [0], dtype=np.int64)
            stats["shortened exact search band"] += 1
    keys = upper_residuals(W, 4, 4)
    if not len(keys):
        return False
    # For |+/-a +/-b| it suffices to keep sums and nonnegative differences.
    i, j = np.triu_indices(len(W))
    p = np.concatenate((W[i]+W[j], W[i]-W[j]))
    p.sort()
    return near(keys, p, 4)

def exact(h):
    b = [1]
    for j in range(h):
        b.append(b[-1]*(2*h-j)//(j+1))
    target = b.pop()//2
    lookup = {x:i for i,x in enumerate(b)}
    out = set()
    def descend(end, remaining, residual, chosen):
        if not residual:
            out.add(tuple(sorted(chosen, key=abs)))
        if not remaining or not end:
            return
        if remaining == 1:
            i = lookup.get(abs(residual), end)
            if i < end:
                out.add(tuple(sorted(chosen+((i+1 if residual>0 else -i-1),),key=abs)))
            return
        lo = bisect_left(b, (abs(residual)+remaining-1)//remaining, 0, end)
        for i in range(lo, end):
            for s in (-1,1):
                descend(i, remaining-1, residual-s*b[i], chosen+(s*(i+1),))
    descend(h,4,target,())
    return sorted(out)

limit = 12288  # m=2h
largest_power = [1]*(limit+1)
for p in range(2,limit+1):
    if largest_power[p] != 1:
        continue
    pk = p
    while pk <= limit:
        for i in range(pk,limit+1,pk):
            largest_power[i] = max(largest_power[i],pk)
        pk *= p

# Independent exact comparison on the small and intermediate rows.
for h in range(1,96):
    sig = exact(h)
    predicted = screen(h, largest_power[h], Counter())
    assert predicted or not sig, (h,sig)
    if h <= 24:
        from math import comb
        w = rounded(h)
        c = comb(2*h,h)
        assert all(abs((w[r-1] if r<=len(w) else 0)*c - Q*comb(2*h,h-r)) < c
                   for r in range(1,h+1))

stats = Counter()
positive = []
start = monotonic()
last = 0
for h in range(1,limit+1):
    if monotonic()-start > 240:
        break
    if screen(h,largest_power[h],stats):
        stats["passed two-plus-two"] += 1
        sig = exact(h)
        if sig:
            positive.append((2*h,sig))
            print("exact normalized signatures (m, signed j+1):",2*h,sig,flush=True)
    last = h
    if h % 2048 == 0:
        print("completed through m",2*h,"seconds",round(monotonic()-start,1),flush=True)
print("COMPLETE sparse census on all even m=2..",2*last,
      "positive rows",len(positive),"signatures",sum(len(s) for _,s in positive))
print("sieve counts",dict(stats),"seconds",round(monotonic()-start,1))
```
