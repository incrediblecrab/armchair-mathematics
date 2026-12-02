```python
from time import monotonic
from math import gcd
import sympy as s

x = s.symbols("x")
qs = (2, 3, 5)
bits = {2: 1, 3: 2, 5: 4}

# Phi_15(x) = A(x^2) + x B(x^2).
def A(y):
    z = y*y
    return 1 + z*(z-1)

def B(y):
    return -(y-1)**2*(y+1)

def numerator(p, y, modulus):
    u = pow(y, p, modulus)
    v = pow(y, (p+1)//2, modulus)
    return (A(y)*A(u) - v*B(y)*B(u)) % modulus

def denominator(y):
    return A(y)**2 - y*B(y)**2

assert s.expand(A(x**2) + x*B(x**2)) == s.cyclotomic_poly(15, x)
assert s.expand(denominator(x)) == s.cyclotomic_poly(15, x)
for p in (7, 11, 101):
    f = s.cyclotomic_poly(15*p, x, polys=True)
    E = s.Poly.from_list(f.all_coeffs()[::2], x)
    for ell in (7, 11, 31, 61):
        L = ell**2
        for y in (3, ell+3, pow(3, ell, L)):
            assert numerator(p,y,L) == int(E.eval(y))*denominator(y) % L

# A simple root of E_p mod ell lifts to Q_ell. To ensure that it
# belongs to the noncyclotomic part even when E_p has not been factored,
# reject any root whose Teichmuller representative is a root mod ell^2.
ps = list(s.sieve.primerange(7, 10**6+1))
missing = dict.fromkeys(ps, 7)
maximum = {}
seed = {}
start = monotonic()
for ell in s.primerange(3, 2000):
    if not missing or monotonic()-start > 255:
        break
    L = ell*ell
    M = 2*(ell-1)
    active = [q for q in qs if (ell-1)%q == 0]
    active_mask = sum(bits[q] for q in active)
    residues = []
    for r in range(2, ell):
        if denominator(r)%ell == 0:
            continue
        mask = sum(bits[q] for q in active if pow(r,(ell-1)//q,ell) != 1)
        if mask:
            residues.append((r, pow(r,ell,L), mask))
    rows = {}
    for p, need in list(missing.items()):
        if not (need & active_mask):
            continue
        a = p % M
        if a not in rows:
            row = []
            for r, tau, mask in residues:
                if numerator(a,r,ell):
                    continue
                # tau^(ell-1) = 1 mod ell^2, so N_p(tau) depends only on a.
                value = numerator(a,tau,L)
                if value:
                    assert value%ell == 0
                    row.append((r,tau,value,mask))
            rows[a] = row
        for r,tau,value,mask in rows[a]:
            found = need & mask
            if not found:
                continue
            delta = (numerator(p,tau+ell,L)-value)%L
            assert delta%ell == 0
            if not delta:
                continue
            for q in active:
                if found & bits[q]:
                    cert = (p,ell,r,value,delta//ell,pow(r,(ell-1)//q,ell))
                    if q not in maximum or maximum[q][1] < ell:
                        maximum[q] = cert
                    if p == 7:
                        seed[q] = cert
            need &= ~found
            if not (need & active_mask):
                break
        if need:
            missing[p] = need
        else:
            del missing[p]
    if ell in (31, 101, 251, 503):
        print("through ell",ell,"primes with any missing witness",len(missing),flush=True)

print("Range 7 <= p <= 10^6:",len(ps),"primes; all three noncyclotomic-root witnesses:",
      len(ps)-len(missing))
print("Missing by q:",{q:sum(bool(v & bits[q]) for v in missing.values()) for q in qs})
print("First unresolved (p, missing q):",
      [(p,[q for q in qs if need & bits[q]]) for p,need in list(missing.items())[:30]])
print("Certificates (p,ell,r,N_p(tau) mod ell^2,N'_p(r) mod ell,power residue):")
print("seed",seed,"largest witness ell for each q",maximum)
```
