```python
from fractions import Fraction
from math import gcd, isqrt, prod
from sympy import factorint, isprime, primerange

def progression(B):
    a, d = 431, 840
    qs = [int(q) for q in primerange(3, B + 1) if q % 4 == 3]
    for q in qs:
        if q >= 11:
            a += d * (((pow(2, -1, q) - a) * pow(d, -1, q)) % q)
            d *= q
    assert 0 <= a < d and gcd(a, d) == 1
    assert all((2*a - 1) % q == 0 for q in qs)
    return a, d, qs

def primes_in_class(a, d, count):
    lower = 10_000_002
    p = lower + (a - lower) % d
    while count:
        assert p < 2**64  # deterministic primality range
        if isprime(p):
            yield p
            count -= 1
        p += d

def examine(p, qs):
    t = 2*p
    W = isqrt(t)//5
    assert t % 16 == 14 and ((p-1)//10) % 21 == 1
    survivors = good = rf = 0
    first = None
    for w in range(W + 1):
        m = t - 25*w*w
        # The odd part must be 1 mod 4; here this rejects exactly 4 | w.
        if w % 4 == 0:
            continue
        r = m if w % 2 else m//2
        assert r % 4 == 1
        for q in qs:
            parity = 0
            while r % q == 0:
                r //= q
                parity ^= 1
            if parity:
                break
        else:
            survivors += 1
            fs = factorint(r)
            if any(q % 4 == 3 and e % 2 for q, e in fs.items()):
                continue
            good += 1
            if first is None:
                first = w
            r2 = 4 * prod(e+1 for q, e in fs.items() if q % 4 == 1)
            rf += (1 if w == 0 else 2) * r2
    return W, survivors, good, rf, first

def witness(p, w):
    n = (p-1)//10
    m = 2*p - 25*w*w
    for a in range(1, isqrt(m)+1, 2):
        b = isqrt(m-a*a)
        if a*a + b*b != m:
            continue
        u = a if a % 5 == 1 else -a
        v = b if b % 5 == 1 else -b
        x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
        assert (10*x+1, 5*(y+z)+1, y-z) == (u,v,w)
        assert x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2 == n
        return n, (u,v,w), (x,y,z)
    raise AssertionError((p,w))

def miss_certificate(p):
    t = 2*p
    blocks = {}
    for w in range(isqrt(t)//5 + 1):
        fs = factorint(t-25*w*w)
        q = min(q for q,e in fs.items() if q % 4 == 3 and e % 2)
        blocks.setdefault(int(q), []).append(w)
    return blocks

print("S = locally surviving w; G = w actually giving two squares; "
      "r_f counts signed ordered triples")
distinct = set()
for B, count in [(7,64), (11,32), (19,24), (23,12), (31,8), (43,4), (47,1)]:
    a, d, qs = progression(B)
    density = Fraction(3,4) * prod(Fraction(q-1,q+1) for q in qs)
    rows = []
    for p in primes_in_class(a, d, count):
        distinct.add(p)
        W, S, G, rf, w = examine(p, qs)
        if not rf:
            print("MISS", B, p, (p-1)//10, "q -> all assigned w:",
                  miss_certificate(p), flush=True)
            raise SystemExit
        rows.append((p,W,S,G,rf,w))
    hardest = max(rows, key=lambda row: (row[5], -row[0]))
    p,W,S,G,rf,w = hardest
    print("B", B, "CRT (residue,modulus)", (a,d), "count", count,
          "p range", (rows[0][0],rows[-1][0]),
          "sum S / sum(W+1)", f"{sum(r[2] for r in rows)}/{sum(r[1]+1 for r in rows)}",
          "predicted fraction", str(density), "predicted S/sqrt(t)", str(density/5),
          "min G", min(r[3] for r in rows), "min r_f", min(r[4] for r in rows),
          flush=True)
    print("  largest least w: (p,W,S,G,r_f,w)", hardest,
          "certificate (n,(u,v,w),(x,y,z))", witness(p,w), flush=True)
print("Distinct primes tested:", len(distinct), "misses: 0")
```
