```python
from math import gcd
from fractions import Fraction

H = 10**30

def iroot(n, s):
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + s - 1) // s)
    while True:
        y = ((s - 1)*x + n // x**(s - 1)) // s
        if y >= x:
            return x
        x = y

def cylinder(p, q, k, s):
    # The two finite CF expansions of p/q give its two Farey parents.
    t = pow(p, -1, q)
    h = (p*t - 1)//q
    L = (p+h)**s - k*(q+t)**s
    R = (2*p-h)**s - k*(2*q-t)**s
    return h, t, L, R

def scan(s):
    B = iroot(H, s)
    assert B**s <= H < (B+1)**s
    powers = [p**s for p in range(B+1)]
    perfect = set(powers)
    best_n, best_z, best = 0, 1, None
    comparisons = 0
    for q in range(2, B):
        V = powers[q]
        # M^2/P^3 <= q^(2s-3)/(D^3 k p^3). A larger defect
        # cannot improve the certified incumbent, even before gcd tests.
        T = (iroot(best_z*q**(2*s-3)//(2*(q+1)**3*best_n), 3)
             if best_n else V)
        far = V - T
        for p in range(q+1, B+1):
            A = powers[p]
            k, r = divmod(A, V)
            if r == 0 or T < r < far:
                continue
            if 2*r > V:
                k += 1
                d = r - V
            else:
                d = r
            U = A - d
            if k < 2 or U > H or k in perfect or gcd(p,q) != 1 or gcd(p,k) != 1:
                continue
            M, P = min(A,U), abs(d)*p*k*q
            n, z = M*M, P**3
            comparisons += 1
            if n*best_z <= best_n*z:
                continue
            h, t, L, R = cylinder(p,q,k,s)
            if not (L < 0 < R):
                assert n <= z
                continue
            if n > z:
                print("HIT (s,p,q,k,d,M,P,M^2,P^3,h,t,L,R)",
                      (s,p,q,k,d,M,P,n,z,h,t,L,R), flush=True)
                raise SystemExit
            best_n, best_z, best = n, z, (p,q,k,d)
    return B, (B-1)*(B-2)//2, comparisons, Fraction(best_n,best_z), best

overall = (Fraction(0), None)
total_pairs = 0
for s in range(7, 63):
    B, pairs, comparisons, ratio, best = scan(s)
    total_pairs += pairs
    if ratio > overall[0]:
        overall = ratio, (s,best)
    print("s", s, "pmax", B, "pairs", pairs, "full comparisons", comparisons,
          "hits 0; nearest-k convergent max", ratio if best else None,
          "(p,q,k,d)", best, flush=True)
assert 3**62 <= H < 3**63
print("total pairs", total_pairs, "largest nearest-k convergent R", overall)
```
