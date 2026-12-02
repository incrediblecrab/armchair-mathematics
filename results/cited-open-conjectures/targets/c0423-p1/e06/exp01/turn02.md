```python
from itertools import product
from math import gcd
from sympy import factorint
from functools import cache

# (absolute discriminant, A, B, C) from the exhaustive reduction in turn 1.
rows = [
 (3,1,1,1),(4,1,0,1),(20,2,2,3),(35,3,1,3),(40,2,0,5),
 (51,1,1,13),(67,1,1,17),(72,1,0,18),(75,3,3,7),(88,1,0,22),
 (99,1,1,25),(100,2,2,13),(115,5,5,7),(120,3,0,10),(123,1,1,31),
 (132,1,0,33),(163,1,1,41),(180,7,4,7),(187,1,1,47),(195,7,1,7),
 (228,1,0,57),(235,5,5,13),(267,1,1,67),(280,7,0,10),(315,7,7,13),
 (340,2,2,43),(408,1,0,102),(420,10,10,13),(435,3,3,37),(483,7,7,19),
 (520,2,0,65),(532,7,0,19),(660,3,0,55),(708,1,0,177),(760,5,0,38),
 (840,3,0,70),(1092,13,0,21),(1320,15,0,22),(1380,10,10,37),
 (1428,19,4,19),(1540,5,0,77),(1848,3,0,154)]
F = {d:(a,b,c) for d,a,b,c in rows}
assert all(4*a*c-b*b == d for d,a,b,c in rows)

@cache
def residues(d, modulus):
    a,b,c = F[d]
    return frozenset((a*x*x+b*x*y+c*y*y)%modulus
                     for x in range(modulus) for y in range(modulus))

# For squarefree m the only local question at 3 or 7 is a unit square
# class of valuation 0 or 1. Mod q^2 distinguishes these exactly.
def possible(d, r, s):
    if 1 not in residues(d,5):
        return False
    for q, v in [(3,r),(7,s)]:
        if not any((10*n+1)%(q*q) and (10*n+1)%(q*q) in residues(d,q*q)
                   for n in range(v,q*q,q)):
            return False
    return True

branches = list(product((1,2),(0,1,2,5)))
active = {key:tuple(d for d in F if possible(d,*key)) for key in branches}
for key, ds in active.items():
    print("n mod (3,7)",key,"compatible |D|:",ds)
use = sorted(set().union(*active.values()))
print("surviving plane identities, local tables for squarefree odd m:")
print("|D| : Q ; m mod 8 ; q : (e mod q, (-D/q)*e mod q for v_q(m)=1, or 0 if impossible)")
for d in use:
    a,b,c = F[d]
    rd = {}
    for q in factorint(d):
        if q == 2:
            continue
        e = a if a%q else c
        assert e%q != 0
        rd[q] = (e%q, (d//q*e)%q)
    print(d,F[d],sorted(r for r in residues(d,8) if r%2),rd)
print("locally impossible in all eight branches:",sorted(set(F)-set(use)))

# Generic prime targets: n=1 mod 3 and n=0,1,5 mod 7; prime p
# avoids all discriminant divisors in the five compatible forms.
# A unit at an odd discriminant divisor q must have quadratic
# character equal to that of a unit diagonal coefficient there.
prime_ds = active[1,0]
assert active[1,1] == active[1,5] == prime_ds
qs = sorted({q for d in prime_ds for q in factorint(d) if q != 2})
def chi(v,q):
    u = pow(v%q,(q-1)//2,q)
    return 0 if not u else 1 if u==1 else -1
from collections import Counter
first = Counter()
uncovered = []
for r8, bits in product((1,3,5,7),product((1,-1),repeat=len(qs))):
    z = dict(zip(qs,bits))
    ds = [d for d in prime_ds if r8 in residues(d,8) and all(
        z[q] == chi(F[d][0] if F[d][0]%q else F[d][2], q)
        for q in factorint(d) if q != 2)]
    if not ds:
        uncovered.append((r8,bits))
    first[ds[0] if ds else None] += 1
print("prime characters at",qs,"first cover by |D| in listed order:",dict(first))
print("uncovered sign cells:",uncovered)
```
