```python
from itertools import combinations_with_replacement, product
from collections import Counter

N = 256
M = N // 2
full = (1 << M) - 1

def rotate(x, t, L):
    return ((x << t) & ((1 << L) - 1)) | (x >> (L - t))

def orbit_rows(L, ones):
    h = L - ones
    deficit = 3*h - L
    assert 1 <= deficit <= 4
    reps = set()
    # Rotate a hole preceding a gap shorter than 3 to position zero.
    for extra in combinations_with_replacement(range(h), deficit - 1):
        gap = [3]*h
        gap[0] -= 1
        for i in extra:
            gap[i] -= 1
        if min(gap) < 1:
            continue
        x = pos = 0
        for step in gap:
            x |= 1 << pos
            pos += step
        assert pos == L
        reps.add(min(rotate(x, t, L) for t in range(L)))
    allrows = {rotate(x, t, L) for x in reps for t in range(L)}
    return reps, allrows  # bits mark holes

def spread(x, p):
    out = 0
    while x:
        b = x & -x
        out |= 1 << (p*(b.bit_length()-1))
        x ^= b
    return out

# O contains the indices i of odd residues 2i+1, and E contains the
# indices a of even residues 2a. A doubling pair a,2a in E requires
# O to avoid i,i+a,i+2a. Write D(O) for all such nonzero directions.
#
# (o,o,o) yields |E intersect odd indices| <= M-|O|. Also 0 not in E.
# Inside Z_M minus {0}, intersect E with the doubling preimage of E:
# |D(O)| >= 3|E| - 2(M-|O|) - (M-1).
# This test is invariant under affine relabeling of O, although the full
# cube condition is not invariant under arbitrary translation.
for odd in (84, 85):
    even = 5*N//8 + 1 - odd
    need = 3*even - 2*(M-odd) - (M-1)
    print("target (odd,even), minimum |D|:", (odd, even), need, flush=True)
    for p in (1, 2, 4, 8, 16, 32, 64):
        L = M//p
        if p*(2*L//3) < odd:
            continue
        # An odd multiplier normalizes any chosen direction to p=gcd(a,M).
        assert p == 1 or p*(2*L//3) == odd
        reps, rows = orbit_rows(L, odd//p)
        rowchoices = [[spread(x,p) for x in sorted(reps)]]
        for j in range(1,p):
            rowchoices.append([spread(x,p) << j for x in sorted(rows)])
        hist = Counter()
        best = -1
        for parts in product(*rowchoices):
            O = full ^ sum(parts)
            oo = O | (O << M)
            # Opposite directions agree, and the order-two direction
            # is impossible since |O|>M/2.
            half = [a for a in range(1,M//2)
                    if not (O & (oo >> a) & (oo >> (2*a)))]
            k = 2*len(half)
            hist[k] += 1
            if k > best:
                best, example = k, (hex(O), half)
        print("normalized gcd", p, "histogram |D|: representative tuples",
              dict(sorted(hist.items())), "surviving tuples",
              sum(v for k,v in hist.items() if k >= need),
              "maximizer (odd mask, positive half-directions)", example,
              flush=True)
```
