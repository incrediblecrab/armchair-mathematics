```python
from functools import lru_cache
from sympy import primerange

@lru_cache(maxsize=3)
def difference(d):
    b = [(-1)**d]
    for i in range(d):
        b.append(-b[-1]*(d-i)//(i+1))
    return b

def rows(n, d, m):
    coeff = [(i, c % m) for i, c in enumerate(difference(d)) if c % m]
    return [{i+t: c for i, c in coeff} for t in range(n-d+1)]

def rank(vectors):
    basis = {}
    for z in vectors:
        while z:
            i = z.bit_length()-1
            if i not in basis:
                basis[i] = z
                break
            z ^= basis[i]
    return len(basis)

def endbit(k, n, typ):
    if typ == 0:
        return 0
    if typ == 1:
        return int(2*k > n)
    return (k + int(2*k > n)) % 2

for n in range(8256, 8262):
    # Separate the contribution of the dyadic rows from that of the
    # middle primes, using coefficients of the full integer difference.
    N = n-3
    d8 = rows(n, N, 8)
    d4 = rows(n, N, 4)
    center = list(range(4096, n-4096+1))
    quarter = sorted({k for row in d8 for k in row
                      if 1664 <= k < 3299 or n-3299 < k <= n-1664})
    ends = set(range(n-6598+1)) | set(range(6598,n+1))
    assert set().union(*d8) <= ends | set(center) | set(quarter)
    for typ in range(3):
        assert all(sum(c*endbit(k,n,typ) for k,c in row.items() if k in ends)%8 == 0
                   for row in d8)

    assert all(row.get(k,0) in (0,2) for row in d4 for k in center)
    assert all(row.get(k,0) in (0,4) for row in d8 for k in quarter)
    assert all(not set(row).intersection(quarter) for row in d4)
    central_checks = [sum((row.get(k,0)//2)<<i for i,k in enumerate(center))
                      for row in d4]
    correction = [sum((row.get(k,0)//4)<<t for t,row in enumerate(d8))
                  for k in quarter]
    rc, rq = rank(central_checks), rank(correction)
    assert rc == rq == 4
    # Once mod 4 holds, the residual four bits mod 8 can be corrected
    # arbitrarily by quarter layers; none of those is in the thirds joins.
    for p in (2749,2753):
        if 3*p <= n:
            third = rows(n,max(N,3*p),p)
            assert not (set().union(*third) & (set(center) | set(quarter)))

    half = []
    for p in (4127,4129):
        if 2*p <= n:
            half.extend((p,row) for row in rows(n,max(N,2*p),p))
    narrow = list(range(4127,n-4127+1))
    assert all(set(row) <= ends | set(narrow) for p,row in half)
    counts = []
    for typ in range(3):
        surviving = []
        for mask in range(1<<len(narrow)):
            if all(sum(c*((mask>>(k-4127))&1 if k in narrow else endbit(k,n,typ))
                       for k,c in row.items())%p == 0 for p,row in half):
                surviving.append(mask)
        counts.append(len(surviving))
        assert surviving == ([0] if typ == 0 else [])

    # A nonconstant central word satisfying the dyadic and the selected
    # endpoint/thirds rows before the middle primes are imposed.
    word = {k for k in center if k%2}
    assert all(sum(row.get(k,0) for k in word)%8 == 0 for row in d8)
    assert all(n-p < min(word) <= max(word) < p for p in primerange(6598,N+1))
    residues = [sum(row.get(k,0) for k in word)%p for p,row in half if p==4127]
    assert any(residues)
    print(n, "dyadic central interval", (center[0],center[-1]),
          "admissible central words per compatible ends/thirds assignment", 1<<(len(center)-rc),
          "active quarter bits / correction rank", (len(quarter),rq),
          "middle-prime completions in endpoint order (zero,step,alternating)",counts,
          "odd-central-word residues mod 4127",residues,flush=True)
```
