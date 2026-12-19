```python
from math import comb
from functools import lru_cache

@lru_cache(maxsize=60000)
def L(b, r):
    return sum(comb(b, i) for i in range(min(b, r) + 1))

def certify(k, s):
    h, e = k + s//2, s % 2

    def upper(p, q):
        # A high D-trace has 2*j-d >= s+1. Order D first and flip
        # the prefix ending at the first time (#ones-#zeros) hits s+1.
        # This is injective (invert at first hit of -(s+1)) and
        # drops the Y-trace size by s+1.
        m = q + 2*k
        return (1 << s)*L(m, k) + (L(p+s, s)-(1 << s))*L(m, k-s-1)

    def tail_gap(t):
        # For t=max(p,q), one endpoint product has this size, and
        # upper(t,t) dominates every selector at (p,q).
        return (L(t+2*h, h) << e) - upper(t, t)

    T = max(s, 2)
    while True:
        row = [tail_gap(T+i) for i in range(h+1)]
        leading = []
        while row:
            leading.append(row[0])
            row = [b-a for a,b in zip(row, row[1:])]
        # tail_gap is a polynomial of degree h. These are its exact
        # coefficients in the basis binom(t-T,i).
        if leading[0] > 0 and min(leading) >= 0:
            break
        T *= 2

    @lru_cache(None)
    def benchmark(p, q):
        return max(L(p+2*i, i)*L(q+2*(h-i), h-i) for i in range(h+1)) << e

    @lru_cache(None)
    def profiles(q):
        m = q+2*k
        rows = []
        for d in range(s+1, 2*k-s):
            jmax = min(k, d)
            tail = [0]*(jmax+2)
            for j in range(jmax, -1, -1):
                tail[j] = tail[j+1]+comb(d,j)*L(m-d, k-j)
            assert tail[0] == L(m,k)
            for a in range((d+s)//2+1, jmax+1):
                assert tail[a] <= L(m,k-s-1)
                base = tail[0]+sum(comb(s,i)*tail[d-a+i] for i in range(1,s+1))
                rows.append((tail[a], base, d, a))
        # Remove only lines dominated for every nonnegative gain.
        kept, largest_base = [], -1
        for high, base, d, a in sorted(rows, reverse=True):
            if base > largest_base:
                kept.append((high, base, d, a))
                largest_base = base
        return kept

    @lru_cache(None)
    def exact(p, q):
        gain = L(p+s,s)-(1<<s)
        return max((base+gain*high,d,a) for high,base,d,a in profiles(q))

    # Both the candidate count and each product count are nondecreasing
    # in p and q at fixed k,s. Compare opposite corners to certify boxes.
    boxes = [(s,T-1,1,T-1)] if s<T else []
    coarse = sharp = points = 0
    while boxes:
        pl,pu,ql,qu = boxes.pop()
        b = benchmark(pl,ql)
        if upper(pu,qu) < b:
            coarse += 1
        elif exact(pu,qu)[0] < b:
            sharp += 1
        elif pl == pu and ql == qu:
            v,d,a = exact(pl,ql)
            print("NON-STRICT CASE (p,q,s,k,d,a), size, best product:",
                  (pl,ql,s,k,d,a), v, b, flush=True)
            return None
        elif (pu-pl)*(ql+k) >= (qu-ql)*(pl+k) and pu>pl:
            mid = (pl+pu)//2
            boxes.extend([(pl,mid,ql,qu),(mid+1,pu,ql,qu)])
            continue
        else:
            mid = (ql+qu)//2
            boxes.extend([(pl,pu,ql,mid),(pl,pu,mid+1,qu)])
            continue
        points += (pu-pl+1)*(qu-ql+1)
    assert points == (T-s)*(T-1)
    benchmark.cache_clear()
    profiles.cache_clear()
    exact.cache_clear()
    return T,coarse,sharp,points

for k in range(3,25):
    results = []
    for s in (*range(3,k,2), *range(2,k,2)):
        result = certify(k,s)
        if result is None:
            raise SystemExit
        results.append(result)
    print("k, s-certified, largest tail cutoff, coarse boxes, exact boxes, finite (p,q,s) points:",
          k,len(results),max(r[0] for r in results),
          *(sum(r[i] for r in results) for i in (1,2,3)),flush=True)
print("Strict losses certified for all p>=s, q>=1, 2<=s<k<=24, all feasible d,a.")
```
