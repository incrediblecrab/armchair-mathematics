```python
from functools import cache
from fractions import Fraction
from math import comb, prod

def test(r):
    n, m = 2*r, r+1
    targets = range(2, r+1)

    # W_p = (-1)^p q^shift times a product of q-integers [k].
    def factors(p):
        ks = []
        for i in range(1, p+1):
            ks.extend((i, r-i+1))
        for i in range(p+1, r+1):
            ks.extend((n-2*p if i == p+1 else i-p-1, m+i-p-1))
        assert len(ks) == n and min(ks) > 0
        return m*p-p*(p+1)//2, ks

    data = [factors(p) for p in range(r+1)]
    # At q=x=y=1 the product of the two h's counts every monomial.
    # This bounds the l1 norm of the difference of two distinct slices.
    bound = sum(prod(ks)*comb(2*m+n-p-1, n-p)*comb(2*m+p-1, p)
                for p, (_, ks) in enumerate(data))
    bits = (2*bound).bit_length()
    Z = 1 << bits
    mask = Z-1
    D = max(shift + sum(k-1 for k in ks) for shift, ks in data) + n*(m-1)

    # Evaluating at Z is exact polynomial packing: every signed coefficient
    # lies strictly between -Z/2 and Z/2, even before summing over p.
    def unpack(value):
        out = []
        for _ in range(D+1):
            digit = value & mask
            if digit >= Z//2:
                digit -= Z
            assert abs(digit) <= bound
            out.append(digit)
            value = (value-digit) >> bits
        assert value == 0
        return out

    @cache
    def bracket(k):
        return ((1 << (bits*k))-1)//mask

    W = []
    for p, (shift, ks) in enumerate(data):
        W.append(((-1)**p * prod(bracket(k) for k in ks)) << (bits*shift))
        # Independent check of sign and shift using the unnormalized cells.
        z = Fraction(2)
        Q = z**(-m)
        raw = z**(m*r)/(1-z)**n
        for i in range(1, r+1):
            for j in (1, 2):
                if i <= p:
                    raw *= 1-Q**(2-j)*z**(r-i+1)
                elif (i,j) == (p+1,1):
                    raw *= 1-z**(n-2*p)
                else:
                    raw *= Q**(j-1)-z**(i-p-1)
        assert raw == (-1)**p * 2**shift * prod(2**k-1 for k in ks)

    H = [1]+[0]*n
    for j in range(m):
        for k in range(1, n+1):
            H[k] += H[k-1] << (bits*j)

    @cache
    def xy(a, i):
        return H[i]*H[a-i]

    @cache
    def slice_value(a, c, b):
        return sum(xy(a,i)*xy(c,b-i)
                   for i in range(max(0,b-c), min(a,b)+1))

    @cache
    def schur_at_A(a, u):
        shape = (a-u, u)
        num, den = 1 << (bits*u), 1
        for i, row in enumerate(shape):
            for j in range(row):
                hook = row-j + int(i == 0 and j < u)
                num *= bracket(m+j-i)
                den *= bracket(hook)
        val, rem = divmod(num,den)
        assert rem == 0
        return val

    print(f"r={r} m={m} normalization=q^{3*m*r} J/(q-1)^{n}")
    print("b  low high  positive negative holes  low_coeff high_coeff")
    totals = [0,0,0]
    for b in targets:
        signed = []
        for p in range(r+1):
            a,c = n-p,p
            mult = slice_value(a,c,b)-slice_value(a,c,b-1)
            gl2 = sum(schur_at_A(a,u)*schur_at_A(c,v)
                      for u in range(a//2+1) for v in range(c//2+1)
                      if 0 <= b-u-v <= min(a-2*u,c-2*v))
            assert mult == gl2, (r,b,p)
            signed.append(W[p]*mult)

        coeff = unpack(sum(signed))
        support = [d for d,x in enumerate(coeff) if x]
        if not support:
            print(b, "zero polynomial")
            continue
        lo,hi = support[0],support[-1]
        neg = [d for d in support if coeff[d]<0]
        counts = (len(support)-len(neg), len(neg), hi-lo+1-len(support))
        totals = [x+y for x,y in zip(totals,counts)]
        print(b, lo, hi, *counts, coeff[lo], coeff[hi])
        if neg or b == r:
            parts = [unpack(x) for x in signed]
            assert all(sum(row[d] for row in parts) == coeff[d] for d in range(D+1))
            d = neg[0] if neg else next((d for d in support
                                         if any(row[d]<0 for row in parts)), None)
            if d is not None:
                print("WITNESS" if neg else "Cancellation example",
                      "mu", (r,r), "k", -m, "lambda", (2,)*b+(1,)*(n-2*b),
                      "degree", d, "signed p-terms", [row[d] for row in parts],
                      "sum", coeff[d])
    print("Totals (positive, negative, holes):", *totals, flush=True)

for r in (7,8,9):
    test(r)
```
