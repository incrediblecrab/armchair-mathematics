```python
from math import comb
from itertools import pairwise
from sympy import ZZ, Poly, Symbol, oo
from sympy.polys.rings import ring

# s = 1/q. Divide H_r by q^binom(r,2); the normalized interval
# weight is prod_{i=1}^{j-1}(x-s^i), and the Gaussian binomial uses s.
R, s, x = ring("s,x", ZZ)
z = Symbol("z")
H, C, row = [R.one], [None, R.one], [R.one]

def evaluate(a, t):
    v = 0
    for c in reversed(a):
        v = v*t + c
    return v

def changes(a):
    return sum((u > 0) != (v > 0) for u, v in pairwise([v for v in a if v]))

for r in range(1, 17):
    row = [R.one] + [row[j-1] + s**j*row[j] for j in range(1, r)] + [R.one]
    if r > 1:
        C.append(C[-1]*(x-s**(r-1)))
    h = sum((row[j]*C[j]*H[r-j] for j in range(1, r+1)), R.zero)
    H.append(h)
    n, d = r-1, (r-1)//2
    hx = [[0]*(comb(r, 2)+1) for _ in range(r)]
    for (a, b), c in h.items():
        hx[b][a] = int(c)
    assert hx == hx[::-1] and hx[0] == [1]+[0]*comb(r, 2)
    gamma, G = [], []
    for k in range(d+1):
        a = hx[k][:]
        for j, prev in enumerate(gamma):
            m = comb(n-2*j, k-j)
            for i, v in enumerate(prev):
                a[i] -= m*v
        while a and not a[-1]:
            a.pop()
        assert a[:k] == [0]*k and a[k] == comb(n-k, k) and min(a) >= 0
        gamma.append(a)
        G.append(a[k:])  # G(s,z) = normalized gamma(s,z/s)
    if not d:
        print("r", r, "constant gamma", G, flush=True)
        continue

    # Recover the *symbolic* signed resultant Res_z(G,G') by balanced
    # Kronecker substitution. The Sylvester determinant's coefficient
    # 1-norm is bounded by the product of its row 1-norms.
    norms = [sum(map(abs, a)) for a in G]
    bound = sum(norms)**(d-1) * sum(i*v for i, v in enumerate(norms))**d
    bits = (2*bound).bit_length()
    B = 1 << bits
    vals = [evaluate(a, B) for a in G]
    p = Poly.from_list(vals[::-1], z, domain=ZZ)
    encoded = (-1)**(d*(d-1)//2) * int(p.resultant(p.diff()))
    assert encoded
    Dbound = (2*d-1)*max(len(a)-1 for a in G)
    resultant = []
    while encoded:
        digit = encoded % B
        if digit > B//2:
            digit -= B
        assert abs(digit) <= bound and len(resultant) <= Dbound
        resultant.append(digit)
        encoded = (encoded-digit)//B

    # Descartes on (t+2)^D Res(1/(t+2)), t=q-2. Its positive roots
    # correspond exactly to discriminant zeros in the open interval q>2.
    shifted = [resultant[0]]
    for a in resultant[1:]:
        shifted = [2*shifted[0]+a] + [
            shifted[i-1]+2*shifted[i] for i in range(1, len(shifted))
        ] + [shifted[-1]]
    v = changes(shifted)
    D = max(len(a)-1 for a in G)
    sample = Poly.from_list(
        [sum(c << (D-i) for i, c in enumerate(a)) for a in G[::-1]],
        z, domain=ZZ)
    at_two = int(sample.count_roots(-oo, 0))
    print("r", r, "gamma degree", d, "signed resultant degree", len(resultant)-1,
          "Descartes variations for q>2", v, "sign at q=2",
          (shifted[0]>0)-(shifted[0]<0), "negative gamma roots at q=2", at_two,
          flush=True)
    if r == 5:
        print("r=5: G coefficients in ascending s, by ascending z:", G,
              "signed resultant in ascending s:", resultant, flush=True)
    if v:
        t = Symbol("t")
        Q = Poly.from_list(shifted[::-1], t, domain=ZZ)
        print("exact positive shifted-resultant root intervals:",
              Q.intervals(inf=0), flush=True)
```
