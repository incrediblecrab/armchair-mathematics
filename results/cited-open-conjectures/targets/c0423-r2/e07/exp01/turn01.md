```python
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from importlib.util import find_spec
from ctypes.util import find_library
from math import gcd, prod
from shutil import which
from sympy import primerange, isprime

def construct(Y):
    primes = [int(q) for q in primerange(7, Y + 1) if q % 4 == 3]
    S = [q for q in primes if 2*q <= Y]
    T = [q for q in primes if 2*q > Y]
    D = prod(Fraction(q*q - 2*q + 2, q*q) for q in S)
    V = min(Y//2, len(T)*D.denominator//D.numerator)
    alive = list(range(1, V + 1))
    weight = {j: prod(q if j % q == 0 else q-2 for q in S) for j in alive}
    E0 = Fraction(sum(weight.values()), prod(S))
    assert E0 <= V*D <= len(T)
    constraints = []
    for q in S:
        totals, exceptions = defaultdict(int), defaultdict(int)
        for j in alive:
            weight[j] //= q if j % q == 0 else q-2
            if j % q:
                a = 25*j*j % (q*q)
                totals[a % q] += weight[j]
                exceptions[a] += weight[j]
        score, a = 0, 1
        for r, total in totals.items():
            for lift in range(r, q*q, q):
                s = total - exceptions.get(lift, 0)
                if s > score or (s == score and lift < a):
                    score, a = s, lift
        constraints.append((q, q*q, a))
        alive = [j for j in alive if (a-25*j*j) % q or not (a-25*j*j) % (q*q)]
    assert len(alive) <= len(T)
    assigned = list(zip(alive, T))
    for j, q in assigned:
        constraints.append((q, q*q, (25*j*j + q) % (q*q)))
    constraints.extend((q, q, 1) for q in T[len(alive):])
    A, M = 71, 120
    for q, m, a in constraints:
        assert gcd(M, m) == 1
        A += M * (((a*pow(2, -1, m) - A)*pow(M, -1, m)) % m)
        M *= m
    assert 0 < A < M and gcd(A, M) == 1
    assert all(any((2*A-25*j*j) % q == 0 and
                       (2*A-25*j*j) % (q*q) != 0
                       for q, m, a in constraints if m == q*q)
               for j in range(1, V+1))
    print("Y,B,V,after_S,CRT_bits =", Y, len(T), V, len(alive), M.bit_length())
    return A, M, V, constraints, assigned, D, E0

A, M, V, constraints, assigned, D, E0 = construct(200)
print("Y=200: D, initial expectation =", D, E0)
print("constraints (q,modulus,2p residue) =", constraints)
print("individual assignments (j,q) =", assigned)
print("p CRT: A,M =", A, M)
for Y in (400, 800, 1600):
    construct(Y)

with localcontext() as ctx:
    ctx.prec = 920
    e = Decimal(2000).exp()
    lo, hi = int(e.next_minus()), int(e.next_plus())
    assert lo == hi
first = lo + 1 + (A - lo - 1) % M
assert first > lo and first-M <= lo
small = list(map(int, primerange(2, 50001)))
batch = 4096
discarded_small = discarded_fermat = discarded_mr = 0
start = first
while True:
    flags = bytearray(b'\x01')*batch
    for q in small:
        if M % q:
            j = (-start*pow(M, -1, q)) % q
            if j < batch:
                flags[j::q] = bytes(1 + (batch-1-j)//q)
    found = False
    for j, ok in enumerate(flags):
        if not ok:
            discarded_small += 1
            continue
        p = start + M*j
        if pow(2, p-1, p) != 1:
            discarded_fermat += 1
            continue
        if not isprime(p):
            discarded_mr += 1
            continue
        found = True
        break
    if found:
        break
    start += batch*M
print("first probable prime offset from first member above exp(2000):", (p-first)//M)
print("preceding candidates excluded (small divisor, Fermat, other):",
      discarded_small, discarded_fermat, discarded_mr)
print("p =", p)
print("p digits, W digits =", len(str(p)), len(str(__import__('math').isqrt(2*p)//5)))
print("primality backends:", {s: bool(find_spec(s)) for s in
      ("cypari2", "gmpy2", "flint", "sage")}, "libraries:",
      {s: find_library(s) for s in ("pari", "flint", "gmp")},
      "executables:", {s: which(s) for s in ("gp", "sage", "ecpp", "primo")}, flush=True)
```
