```python
from math import gcd
from sympy import primerange
from collections import Counter

def poly_rem(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length() - g.bit_length())
    return f

def poly_gcd(f, g):
    while g:
        f, g = g, poly_rem(f, g)
    return f

def sweep(p):
    I = sorted({i*i % p for i in range(p)})
    n = len(I)
    mask = (1 << p) - 1
    R = sum(1 << i for i in I if i)
    # Choose the primitive root with sum_{q in QR} omega^q = 0.
    # Then s_0=0, s_QR=1, s_nonresidue=0.
    def right(v, j):
        j %= p
        return (v >> j) | ((v << (p-j)) & mask)

    neg_I = sum(1 << (-i % p) for i in I)
    Ibits = R | 1
    inv2 = (p+1)//2
    for c in range(p):
        ordered = (Ibits & right(neg_I, -c)).bit_count()
        diagonal = (Ibits >> (inv2*c % p)) & 1
        assert ordered - diagonal == (0 if c == 0 else (p+1)//4)

    prev = [0, 0]
    basis = {}
    pivot_rows, skipped, columns = [], [], []
    for k in range(n):
        if k >= 2:
            h = k-1
            prev[k % 2] = (right(prev[k % 2], 1)
                           ^ (R & right(R, h))
                           ^ right(R, h*inv2))
        v = prev[k % 2]
        if p == 79:
            columns.append(v)
        while v:
            a = v.bit_length()-1
            if a not in basis:
                basis[a] = v
                pivot_rows.append(a)
                break
            v ^= basis[a]
        else:
            skipped.append(k)

    if p == 79:
        # Independent check of every entry from actual unordered chords.
        # Work modulo a factor of Phi_p where the QR period vanishes.
        f = poly_gcd(mask, R)
        assert f.bit_length()-1 == (p-1)//2
        pairs = [(i, j, (i+j) % p) for j in I for i in I if i < j]
        divided = [0]*len(pairs)
        for k, col in enumerate(columns):
            centers = [0]*p
            for b, (i, j, c) in enumerate(pairs):
                centers[c] ^= divided[b]
                # D_k=(x_i^k+x_j^k)/(x_i+x_j); D_{k+1}=x_i D_k+x_j^k.
                divided[b] = right(divided[b], -i) ^ (1 << (j*k % p))
            for a in range(p):
                total = 0
                for c, value in enumerate(centers):
                    total ^= right(value, -a*c)
                assert poly_rem(total, f) == ((col >> a) & 1)
        print("p=79: all", p*n, "entries agree with direct chord sums;",
              "rank", len(basis), "pivot rows", pivot_rows,
              "dependent columns", skipped, flush=True)

    assert len(basis) <= n-3
    return n, len(basis)

results = [(p, *sweep(p)) for p in primerange(79, 5001) if p % 16 == 15]
print("Primes tested:", len(results), "first/last (p,N,rank):", results[0], results[-1])
print("Deficit histogram:", sorted(Counter(n-3-r for p,n,r in results).items()))
print("Exceptions (p,N,rank):", [(p,n,r) for p,n,r in results if r < n-3])
```
