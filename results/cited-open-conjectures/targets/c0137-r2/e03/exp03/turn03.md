```python
import numpy as np
import sympy as sp

x = sp.symbols("x")

def trim(v):
    nz = np.flatnonzero(v)
    return v[:int(nz[-1])+1] if len(nz) else v[:0]

def rem(v, m, mask):
    v = (v & mask).copy()
    d = len(m)-1
    assert m[-1] == 1
    for i in range(len(v)-1, d-1, -1):
        if v[i]:
            v[i-d:i+1] = (v[i-d:i+1] - v[i]*m) & mask
    return trim(v[:d])

def bits(v):
    return sum(1 << int(i) for i in np.flatnonzero(v & 1))

def binary_divmod(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length() - b.bit_length()
        q ^= 1 << j
        a ^= b << j
    return q, a

def add_bits(v, b, weight):
    while b:
        low = b & -b
        v[low.bit_length()-1] += weight
        b ^= low

def monic_associate(w, k):
    # w = U*H modulo 2^k, with U = 1 mod 2 a polynomial unit and H monic.
    g = bits(w)
    d = g.bit_length()-1
    h = np.zeros(d+1, dtype=np.int64)
    u = np.zeros(len(w)-d, dtype=np.int64)
    add_bits(h, g, 1)
    u[0] = 1
    for i in range(1, k):
        err = bits((w - np.convolve(u, h)) >> i)
        q, r = binary_divmod(err, g)
        add_bits(u, q, 1 << i)
        add_bits(h, r, 1 << i)
    assert h[-1] == 1 and bits(u) == 1
    assert not np.any((w - np.convolve(u, h)) & ((1 << k)-1))
    return h

def degree_bound(m, constraints, k):
    # Invariant: the putative monic integer factor divides m and every
    # constraint modulo 2^k. The degree of m is therefore an upper bound.
    initial_k = k
    while len(m) > 1:
        mask = (1 << k)-1
        vs = [rem(v, m, mask) for v in constraints]
        vs = [v for v in vs if len(v)]
        if not vs:
            break
        common = int(np.bitwise_or.reduce(np.concatenate(vs)))
        t = (common & -common).bit_length()-1
        if t:
            # Monic division commutes with reduction, so cancelling 2^t
            # preserves divisibility at the decreased precision.
            k -= t
            m = m & ((1 << k)-1)
            vs = [v >> t for v in vs]
        i = min((i for i,v in enumerate(vs) if bits(v)),
                key=lambda i: bits(vs[i]).bit_length())
        h = monic_associate(vs.pop(i), k)
        assert len(h) < len(m)
        constraints, m = [m, *vs], h
    return len(m)-1, initial_k-k

for r, mu in [(47, 20), (71, 12)]:
    phi = np.array(sp.cyclotomic_poly(15*r, x, polys=True).all_coeffs()[::-1],
                   dtype=np.int64)
    base = phi.copy()
    base[0] += 1
    xder = phi * np.arange(len(phi), dtype=np.int64)
    q = np.array([1, 1, 1], dtype=np.int64)
    # From the complete mod-2 screen, every possible repeated monic h
    # has h mod 2 = q^e with 1 <= e <= mu. Thus h divides q^(mu*k)
    # modulo 2^k: q^mu is a multiple of h modulo 2, then take kth powers.
    for k in (4, 8, 12, 16, 24, 32):
        mask = (1 << k)-1
        m = np.array([1], dtype=np.int64)
        for _ in range(mu*k):
            m = np.convolve(m, q) & mask
        v = np.array([0, 1], dtype=np.int64)
        def square(z):
            return rem(np.convolve(z, z), m, mask)
        a = 14
        for _ in range(a-1):
            v = square(v)
        seen, rows = {}, []
        while True:
            dm = (1 << (a-1)) & mask
            key = (v.tobytes(), dm)
            if key in seen:
                break
            assert len(seen) < 80
            seen[key] = a
            s = np.zeros(max(len(v), len(base)), dtype=np.int64)
            s[:len(v)] += v
            s[:len(base)] += base
            t = xder - dm*base
            bound, lost = degree_bound(m, [s, t], k)
            rows.append((a, bound, lost))
            v = square(square(v))
            a += 2
        print("r, precision bits, repeating from even a, period:",
              r, k, seen[key], a-seen[key],
              "| (representative a, degree upper bound, precision bits cancelled):",
              rows, flush=True)
        # A repeated irreducible h has constant +/-1 since h^2 divides S
        # and S(0)=2. Its degree is even, and if quadratic it has no real
        # roots (S is positive on R), hence is cyclotomic, excluded by Lemma 3.1.
        if all(b < 4 for _, b, _ in rows):
            break
```
