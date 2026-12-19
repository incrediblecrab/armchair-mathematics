```python
from math import comb
from functools import lru_cache

# Certify the same word DP by counting selected letters in rectangles
# R(i,j) = [i,b-i] x [j,c-j] of (block count, outside count).
# Positive rectangle weights recover each letter's original weight.
def delta(N, i):
    return comb(N, i) - (comb(N, i-1) if i else 0)

def interval(lo, hi):
    return (1 << (hi+1)) - (1 << lo) if lo <= hi else 0

def check(m, b):
    n, c = 2*m+1, 2*m+1-b
    full = (1 << (b+1))-1
    ds = range(1, m+1)
    target = [0]*(m+1)
    reconstructed = [[0,0] for h in range(b+1)]
    comparisons = branched = tight = 0
    sample = None

    @lru_cache(None)
    def dp(L, U):
        # Maximum NUMBER of letters, counting only those in this rectangle.
        non, low = 0, -1
        for h in range(b+1):
            prev = max(non,low)
            non, low = (max(prev,non+1) if U>>h&1 else prev,
                        prev+1 if L>>h&1 else -1)
        return max(non,low)

    for i in range(b//2+1):
        for j in range(c//2+1):
            wt = delta(b,i)*delta(c,j)
            A, B = b-2*i, c-2*j
            L, U = [interval(max(i,r-(c-j)),min(b-i,r-j)) for r in (m,m+1)]
            for h in range(b+1):
                reconstructed[h][0] += wt*((L>>h)&1)
                reconstructed[h][1] += wt*((U>>h)&1)
            raw = dp(L,U)
            assert raw <= min(A,B)+1
            for d in ds:
                # Number of rank-d positions in this rectangle.
                cap = max(0,min(b-i,d-j)-max(i,d-(c-j))+1)
                assert cap == max(0, min(A+1,B+1,d-i-j+1))
                target[d] += wt*cap
                comparisons += 1
                if raw <= cap:
                    continue

                # cap+1 selected letters force shattering s block points
                # and j outside points: try every possible hole in that probe.
                s = i+cap
                assert s <= b and s+j > d
                worst = 0
                for x in range(s+1):
                    hit = interval(x,x+b-s)
                    # Every outside count in [j,c-j] realizes every y=0..j
                    # on a j-point outside probe, so all y give this same child.
                    worst = max(worst,dp(L & ~hit,U & ~hit))
                    # Also check a parameter-only bound: regardless of ranks,
                    # at most cap distinct h in [i,b-i] escape this interval.
                    assert (interval(i,b-i) & ~hit).bit_count() <= cap
                assert worst <= cap
                branched += 1
                tight += worst == cap
                if (m,b,d,i,j) == (5,5,4,1,1):
                    sample = (raw,cap,s,j,worst)

    assert reconstructed == [[comb(b,h)*comb(c,r-h) for r in (m,m+1)]
                             for h in range(b+1)]
    assert target[1:] == [comb(n,d) for d in ds]
    dp.cache_clear()
    return comparisons,branched,tight,sample

counts = [0,0,0]
slices = 0
for m in range(2,26):
    for b in range(1,m+1):
        a,bh,t,ex = check(m,b)
        counts = [counts[0]+a,counts[1]+bh,counts[2]+t]
        slices += m
        if ex:
            print("n=11,b=5,d=4,i=j=1: raw,rank-d cap,s,t,worst hole DP:",ex)
print("All odd n=5..51, b=1..m, d=1..m. Slices:",slices)
print("Rectangle caps checked, caps requiring a hole, tight hole bounds:",counts)
print("All original letter weights and C(n,d) recovered exactly as positive rectangle sums.")
```
