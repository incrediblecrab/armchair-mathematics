```python
from itertools import combinations
from collections import Counter
from math import comb

# A cyclic no-111 mask of weight k has m-k zeros. Successive zero
# gaps are 1,2,3, so their deficits from 3 sum to 3*(m-k)-m.
def gap_necklaces(m, k):
    n = m-k
    deficit = 3*n-m
    seen = set()
    for twos in range(deficit//2+1):
        for I in combinations(range(n), twos):
            rest = [i for i in range(n) if i not in I]
            for J in combinations(rest, deficit-2*twos):
                a = [0]*n
                for i in I: a[i] = 2
                for j in J: a[j] = 1
                a = tuple(a)
                if a in seen: continue
                seen.update(a[i:]+a[:i] for i in range(n))
                zeros = 0
                t = 0
                for d in a:
                    zeros |= 1 << t
                    t += 3-d
                assert t == m
                yield ((1 << m)-1) ^ zeros

def rot(x, s, m):
    s %= m
    return ((x << s) | (x >> (m-s))) & ((1 << m)-1)

def pair_starts(H, d, m):
    # For B3(dg, r+ug, r+vg), the allowed u,v are in T.
    # After removing the carry by a common rotation, the doubled
    # row cannot occupy both s and s+d for any s in T+T.
    T = H & rot(H, -d, m)
    sums = 0
    bits = T
    while bits:
        b = bits & -bits
        sums |= rot(T, b.bit_length()-1, m)
        bits -= b
    return sums

def double_cap(H, m):
    D1, D2 = (pair_starts(H, d, m) for d in (1,2))
    flags = [((D1 >> ((j-1)%m)) & 1, (D2 >> ((j-2)%m)) & 1)
             for j in range(m)]
    # Last two bits form state 0..3. Close the walk to enforce wraparound.
    best = 0
    for start in range(4):
        p = [-1000]*4
        p[start] = 0
        for ban1, ban2 in flags:
            a,b,c,d = p
            ac = max(a,c)
            p = (ac, 1+(a if ban2 else ac), max(b,d),
                 -1000 if ban1 else b+1)
        best = max(best, p[start])
    return best

for m,k in [(32,21),(64,42),(64,41)]:
    hist = Counter()
    worst, witness, labeled = -1, None, 0
    for H in gap_necklaces(m,k):
        assert H.bit_count() == k and not (H & rot(H,1,m) & rot(H,2,m))
        cap = double_cap(H,m)
        hist[cap] += 1
        labeled += len({rot(H,j,m) for j in range(m)})
        if cap > worst:
            worst, witness = cap, H
    n, e = m-k, 3*(m-k)-m
    gap_sequences = sum(comb(n,i)*comb(n-i,e-2*i) for i in range(e//2+1))
    assert labeled*n == m*gap_sequences
    if m == 32: assert worst == 12
    baseline = 5*m//8
    print("order",m,"weight",k,"labeled masks",labeled,"rotation orbits",sum(hist.values()))
    print("exact doubled-row cap : number of orbits",sorted(hist.items()))
    print("worst cap",worst,"source mask hex",hex(witness))
    # Each doubled row has at most two source rows. Is the deficit
    # enough to pay for twice this source's excess above the baseline?
    print("baseline minus worst cap",baseline-worst,
          "twice source excess",2*(k-baseline),flush=True)
```
