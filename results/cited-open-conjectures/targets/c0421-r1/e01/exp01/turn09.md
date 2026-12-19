```python
from math import isqrt
from hashlib import sha256
from sympy import Poly, symbols

# Exhaust the ell=7 signed prefix through p=1,000,000, then certify
# a full-range survivor, not just a prefix survivor, at each match.
limit = 1_000_000
sieve = bytearray(b"\x01") * (limit + 1)
sieve[:2] = b"\x00\x00"
for q in range(2, isqrt(limit) + 1):
    if sieve[q]:
        sieve[q*q::q] = b"\x00" * ((limit - q*q)//q + 1)

Y = symbols("Y")
rows = [3*Y-1, 5*Y-3, 35*Y**2-30*Y+3,
        63*Y**2-70*Y+15, 231*Y**3-315*Y**2+105*Y-5]
f = Poly(Y, Y)
for row in rows:
    f *= Poly(row, Y)
bad = int(f.LC() * f.discriminant())

def q6_all_nonresidue(p):
    # Test Y^m = -1 modulo Q6. Triples are in ascending powers of Y.
    inv = pow(231, -1, p)
    C, B, A = (5*inv % p, -105*inv % p, 315*inv % p)
    def mul(u, v):
        a,b,c = u
        d,e,f = v
        z4 = c*f % p
        z3 = (b*f+c*e+A*z4) % p
        return ((a*d+C*z3) % p, (a*e+b*d+C*z4+B*z3) % p,
                (a*f+b*e+c*d+B*z4+A*z3) % p)
    e, acc, v = (p-1)//2, (1,0,0), (0,1,0)
    while e:
        if e & 1:
            acc = mul(acc, v)
        v = mul(v, v)
        e >>= 1
    return acc == (p-1,0,0)

def full_product_or_hit(c, p):
    # T_r = r! Q_r(c); stop at the first zero or return the product
    # of the unscaled Q_r(c) over every row required by the conjecture.
    m = (p-1)//2
    prev, cur, fac, num, den = 1, 1, 1, 1, 1
    for r in range(1, m):
        prev, cur = cur, ((2*r+1)*(c if r&1 else 1)*cur-r*r*prev) % p
        if not cur:
            return 0, r+1
        num = num*cur % p
        fac = fac*(r+1) % p
        den = den*fac % p
    return num*pow(den, -1, p) % p, None

records = []
failures = []
char_count = 0
for p in range(13, limit+1, 2):
    if not sieve[p] or p % 8 not in (1,7) or bad % p == 0:
        continue
    m = (p-1)//2
    if not (all(pow(q,m,p)==1 for q in (3,5,11)) and pow(7,m,p)==p-1):
        continue
    char_count += 1
    # The character tests give P2,P3 split, Q4 split with nonsquare
    # norm, and Q5 irreducible with nonsquare norm. Q6 is the last row.
    if not q6_all_nonresidue(p):
        continue
    tested = []
    for c in range(7,p):
        if pow(c,m,p) != p-1:
            continue
        value, hit = full_product_or_hit(c,p)
        if value:
            records.append((p,c,value,len(tested)+1))
            break
        tested.append((c,hit))
    else:
        assert len(tested) == m
        failures.append(p)
        print("COUNTEREXAMPLE (p, nonresidue and first vanishing row):",
              p, tested, flush=True)

assert [r[:3] for r in records if r[0]<=16384] == [
    (239,7,146),(12671,7,574),(12841,7,3302)]
digest = sha256("".join(f"{p},{c},{v}\n" for p,c,v,t in records).encode()).hexdigest()
print("ell=7; bound, good character passes, signed matches, counterexamples:",
      limit, char_count, len(records)+len(failures), failures)
print("(p, least certified survivor, Q product, nonresidues tried):")
print("first:", records[:4], "last:", records[-3:])
print("most trials:", max(records, key=lambda r:r[3]))
print("SHA256 of increasing-p lines 'p,c,product\\n':", digest)
```
