```python
from hashlib import sha256
from sympy import primerange

def witness_product(p, m, c):
    # v_r = r! Q_r(c). All factorials through m are units modulo p.
    a = b = scaled_product = 1
    for r in range(1, m):
        a, b = b, ((2*r + 1)*(c if r & 1 else 1)*b - r*r*a) % p
        if b == 0:
            return 0
        scaled_product = scaled_product*b % p
    return scaled_product

def sector_witnesses(p):
    m = p//2
    found = {}
    for c in range(2, p):
        if pow(c, m, p) != p-1:
            continue
        sign = 1 if pow(1-c, m, p) == 1 else -1
        if sign not in found:
            v = witness_product(p, m, c)
            if v:
                found[sign] = (c, v)
                if len(found) == 2:
                    break
    fac = denom = 1
    for r in range(2, m+1):
        fac = fac*r % p
        denom = denom*fac % p
    inv = pow(denom, -1, p)
    return {s: (c, v*inv % p) for s, (c, v) in found.items()}

bands = [(53, 1000), (1000, 10000), (10000, 20000),
         (20000, 40000), (40000, 80000)]
digest = sha256()
for lo, hi in bands:
    n = both = 0
    largest = {1: (0, 0), -1: (0, 0)}
    for p in primerange(lo+1, hi+1):
        if p % 24 != 7:
            continue
        w = sector_witnesses(p)
        n += 1
        both += len(w) == 2
        if not w:
            # Print one vanishing index per nonresidue if coverage is complete.
            m = p//2
            certificate = []
            for c in range(2, p):
                if pow(c, m, p) != p-1:
                    continue
                a = b = 1
                for r in range(1, m):
                    a, b = b, ((2*r+1)*(c if r & 1 else 1)*b - r*r*a) % p
                    if not b:
                        certificate.append((c, r+1))
                        break
            assert len(certificate) == m
            print("COUNTEREXAMPLE:", p, certificate, flush=True)
            raise SystemExit
        for sign, (c, v) in w.items():
            assert v != 0 and pow(c, p//2, p) == p-1
            assert pow(1-c, p//2, p) == sign % p
            if c > largest[sign][0]:
                largest[sign] = (c, p)
        wp, wm = w.get(1, (0, 0)), w.get(-1, (0, 0))
        digest.update(("%d %d %d %d %d\n" % (p, *wp, *wm)).encode("ascii"))
        if p in (79, 103, 127, 10303, 10687, 21487, 40087, 46447) or len(w) != 2:
            print("p, (+ witness, product), (- witness, product):", p, wp, wm)
    print("band, primes, certified in both sectors, largest least (c,p) per sector:",
          (lo, hi), n, both, largest, flush=True)
print("SHA256 of ascending ASCII 'p c_plus product_plus c_minus product_minus\\n':",
      digest.hexdigest())
```
