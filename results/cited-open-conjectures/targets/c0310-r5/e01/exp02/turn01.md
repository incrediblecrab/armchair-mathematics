```python
from math import factorial
from time import monotonic
import numpy as np
from sympy import isprime

def scan(R, s):
    specs = []
    for r in range(2, R + 1):
        for p in range(1, r):
            for q in range(p + 1, r + 1):
                specs.append((r, (p,), (q,), r * (s + r + 1) - p - q))
        if s == 0 and r % 2 == 0:
            specs.append((r + 1, (r, r + 1), (r//2, r//2 + 1), r*r))
    specs.sort()
    maxL = max(L for L, P, Q, D in specs)
    N = 1 << max(D for L, P, Q, D in specs).bit_length()
    rev = np.array([int(f"{j:0{N.bit_length()-1}b}"[::-1], 2) for j in range(N)])
    groups = [[] for _ in range(maxL + 1)]
    for spec in specs:
        groups[spec[0]].append(spec)

    # Every coefficient is bounded absolutely by the unsigned Leibniz sum at t=1.
    bound = max(factorial(L + 1 - len(P)) * (s + 2*L + 1)**D
                for L, P, Q, D in specs)
    widths = [D//2 + 1 for L, P, Q, D in specs]
    crt = np.zeros(sum(widths), dtype=object)
    modulus = 1
    prime_index = (1 << 26)//N
    primes = 0

    def powers(a, p, n):
        out = [1]
        for j in range(1, n):
            out.append(out[-1]*a % p)
        return np.array(out, dtype=np.int64)

    def evaluated_minors(p, w, c):
        t = c * powers(w, p, N) % p
        m = [np.ones(N, dtype=np.int64)]
        for n in range(1, s + 2*maxL + 1):
            v = np.ones_like(t)
            for h in range(1, n + 1):
                v = v * ((h + (n + 1 - h)*t) % p) % p
            m.append(v)
        det = np.ones_like(t)
        X = np.empty((N, 0, 0), dtype=np.int64)
        out = []
        for L in range(maxL + 1):
            v = m[s + 2*L]
            if L:
                u = np.stack(m[s+L:s+2*L], axis=1)
                z = (X @ u[:, :, None])[:, :, 0] % p
                v = (v - (u*z).sum(axis=1)) % p
            if np.any(v == 0):
                return None
            inv = np.fromiter((pow(int(i), -1, p) for i in v), np.int64, N)
            det = det*v % p
            Y = np.empty((N, L+1, L+1), dtype=np.int64)
            Y[:, L, L] = inv
            if L:
                g = z*inv[:, None] % p
                Y[:, :L, :L] = (X + g[:, :, None]*z[:, None, :]) % p
                Y[:, L, :L] = Y[:, :L, L] = -g % p
            X = Y
            for _, P, Q, D in groups[L]:
                if len(P) == 1:
                    v = X[:, Q[0], P[0]]
                else:
                    a, b = P
                    i, j = Q
                    v = (X[:, i, a]*X[:, j, b] - X[:, i, b]*X[:, j, a]) % p
                sign = (-1)**(sum(P) + sum(Q))
                out.append(sign*det*v % p)
        return np.stack(out)

    while modulus <= 2*bound:
        prime_index += 1
        p = prime_index*N + 1
        if not isprime(p):
            continue
        assert (maxL + 2)*p*p < 2**63
        w = 1
        g = 1
        while pow(w, N//2, p) == 1:
            g += 1
            w = pow(g, (p-1)//N, p)
        c = 2
        while True:
            vals = evaluated_minors(p, w, c)
            if vals is not None:
                break
            c += 1

        # Exact inverse NTT on the coset c*<w>; degree < N prevents aliasing.
        a = np.ascontiguousarray(vals[:, rev])
        h = 1
        while h < N:
            blocks = a.reshape(len(specs), -1, 2*h)
            u = blocks[:, :, :h].copy()
            v = blocks[:, :, h:] * powers(pow(w, -N//(2*h), p), p, h) % p
            blocks[:, :, :h] = (u + v) % p
            blocks[:, :, h:] = (u - v) % p
            h *= 2
        a = a * (powers(pow(c, -1, p), p, N)*pow(N, -1, p) % p) % p
        for row, (_, _, _, D) in zip(a, specs):
            assert not row[D+1:].any() and np.array_equal(row[:D+1], row[D::-1])
        residues = np.concatenate([row[:width] for row, width in zip(a, widths)])
        step = ((residues - (crt % p).astype(np.int64)) * pow(modulus, -1, p)) % p
        crt += modulus * step.astype(object)
        modulus *= p
        primes += 1

    crt[crt > modulus//2] -= modulus
    offset = zeros = coefficients = 0
    for (L, P, Q, D), width in zip(specs, widths):
        half = crt[offset:offset+width].tolist()
        offset += width
        full = half + (half[::-1] if D % 2 else half[-2::-1])
        coefficients += len(full)
        zeros += full.count(0)
        if min(full) < 0:
            k = next(k for k, x in enumerate(full) if x < 0)
            print("NEGATIVE (L,s,P,Q,k,coefficient):", (L,s,P,Q,k,full[k]), flush=True)
            return False
        if s == 0 and (L,P,Q) == (2,(1,),(2,)):
            assert full == [4,19,19,4]
            print("control:", full, flush=True)
        if s == 0 and (L,P,Q) in [(4,(2,),(4,)), (5,(4,5),(2,3))]:
            print("sample (L,s,P,Q,D); selected (k,coefficient):",
                  (L,s,P,Q,D), [(k,full[k]) for k in sorted({0,5,D//2})], flush=True)
    print("R,s,minors,coefficients,zeros,negatives,CRT primes:",
          (R,s,len(specs),coefficients,zeros,0,primes), flush=True)
    return True

start = monotonic()
for s in (0,1,2,3,4,8,12):
    if not scan(14, s) or monotonic() - start > 225:
        break
print("elapsed seconds:", round(monotonic()-start, 1))
```
