```python
from functools import cache
from math import comb

def gaps(r, mask):
    cuts = [0]
    while mask:
        bit = mask & -mask
        cuts.append(bit.bit_length())
        mask ^= bit
    cuts.append(r)
    return [b-a for a,b in zip(cuts, cuts[1:])]

# Verify the closed flag-count formula obtained by specifying the first
# and last T flats. Here a<c are the gaps entering T and leaving T.
for q in (2, 3, 7, 16, 31):
    rmax = 13
    qi = [(q**j-1)//(q-1) for j in range(rmax+1)]
    @cache
    def B(k,j):
        if not 0 <= j <= k:
            return 0
        if not j:
            return 1
        return B(k-1,j-1) + q**j*B(k-1,j)

    @cache
    def flags(k,mask):
        if not mask:
            return 1,1,0
        j = mask.bit_length()
        p,t,s = flags(j, mask ^ (1 << (j-1)))
        return (B(k,j)*p,
                B(k-1,j)*p + B(k-1,j-1)*t,
                B(k-2,j-2)*s + q**(2*j-2)*B(k-2,j-1)*t)

    count = 0
    for r in range(2,rmax+1):
        for mask in range(1 << (r-1)):
            f,_,s = flags(r,mask)
            pos = prev = numerator = 0
            for d in gaps(r,mask):
                if pos:
                    numerator += q**(2*pos-2)*prev*qi[d]
                prev += qi[d]
                pos += d
            assert s*qi[r]*qi[r-1] == f*numerator
            count += 1
    print("q =", q, "closed slope formula verified for", count, "rank sets")

# Inspect exact leading q-degrees of individual flags, before the
# flag-h inclusion-exclusion. For prescribed stable missing ranks S,
# only the flag missing exactly S should attain degree N-|S|.
for r in range(6,21):
    N = comb(r,2)
    A = [0]*((r+1)//2)
    L = [0]*len(A)
    for mask in range(1 << (r-1)):
        ds = gaps(r,mask)
        # Largest stable S contained in the missing ranks and avoiding r-1.
        jmax = sum(d//2 for d in ds[:-1]) + (ds[-1]-1)//2
        eligible = max(ds) <= 2 and ds[-1] == 1
        degree = N - sum(d*(d-1)//2 for d in ds)
        target = N-jmax
        assert degree <= target and (degree == target) == eligible
        if degree == target:
            A[jmax] += 1

        # In a summand for gaps a<c the slope degree exceeds degree by
        # d_a-d_c-1-2*(r-end_of_gap_c); its leading coefficient is 1.
        end = largest = ways = ties = 0
        best = -4*r
        for d in ds:
            end += d
            if ways:
                gain = largest-d-1-2*(r-end)
                if gain > best:
                    best, ties = gain, ways
                elif gain == best:
                    ties += ways
            if d > largest:
                largest,ways = d,1
            elif d == largest:
                ways += 1
        assert degree+best <= target
        assert (degree+best == target) == (eligible and jmax>0)
        if degree+best == target:
            assert ties == jmax
            L[jmax] += ties
    assert A == [comb(r-1-j,j) for j in range(len(A))]
    assert L == [j*a for j,a in enumerate(A)]
    print("rank",r,": leading-degree and multiplicity test passed for all",
          1 << (r-1),"rank sets",flush=True)
    if r == 20:
        print("limiting intercept and slope coefficients:", A, L)
```
