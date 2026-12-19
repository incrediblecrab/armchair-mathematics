```python
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
from sympy import divisors, factorint, primerange, totient

# Only cyclic columns can have nonzero weight in Mx = |G|*1.
# Reconstruct those columns for Dickson's subgroup list for PSL2(q).
# The list includes every maximal subgroup, but some entries can be
# nonmaximal or conjugate under an outer automorphism; neither changes
# the minimum. No unspecified class fusion is used in the count.
LIMIT = 4096
threshold = Fraction(89, 325)
records = []
hits = []
checks = {4: Fraction(1,3), 5: Fraction(1,3), 7: Fraction(2,7),
          8: Fraction(3,7), 9: Fraction(13,36), 11: Fraction(23,66),
          13: Fraction(3,7), 16: Fraction(7,15), 17: Fraction(4,9),
          19: Fraction(9,20)}

def scan(p, f, q):
    d = gcd(2, q-1)
    a, b = (q-1)//d, (q+1)//d
    N = q*(q*q-1)//d
    # F_p-lines in the translation group have two G-orbits precisely
    # when p is odd and all F_p-scalars are squares in F_q.
    u = 2 if p != 2 and f % 2 == 0 else 1
    unip = [('U'+str(i), p) for i in range(u)]
    unit = ('1', 1)
    normalizer = {unit: N}
    for t, tag in [(a,'S'), (b,'N')]:
        for k in divisors(t):
            if k > 1:
                normalizer[tag,k] = 2*t
    for c in unip:
        normalizer[c] = N // ((q*q-1)//((p-1)*u))
    C = sorted(normalizer, key=lambda c: c[1])

    # The cyclic row of order h has one subgroup of each divisor order.
    # Within either maximal torus type there is one G-class per order.
    x = {}
    for i, (tag,h) in enumerate(C):
        s = 0
        for c in C[:i]:
            if c == unit or (c[0] == tag and h % c[1] == 0):
                m,r = divmod(normalizer[c],h)
                assert not r
                s += x[c]*m
        diag,r = divmod(normalizer[tag,h],h)
        assert not r
        w,r = divmod(N-s,diag)
        assert not r and w > 0
        assert w == (N//normalizer[tag,h])*int(totient(h))
        x[tag,h] = w
    assert sum(x.values()) == N

    rows = []
    def test(name, H, counts, both=False):
        if H == N:
            return
        assert N % H == 0 and H < N
        sub = Counter({unit:1})
        for k,number in counts.items():
            if k == p:
                targets = unip if both else unip[:1]
                mult,r = divmod(number,len(targets))
                assert not r
                for c in targets:
                    sub[c] += mult
            else:
                candidates = [c for c in C if c[1]==k]
                assert len(candidates)==1, (q,name,k,candidates)
                sub[candidates[0]] += number
        # A diagonal outer conjugate may interchange the two U-columns.
        # They have equal weights, so it has exactly the same D.
        marks = {}
        for c in C:
            m,r = divmod(sub[c]*normalizer[c],H)
            assert not r, (q,name,c)
            marks[c] = m
        assert sum(sub[c]*int(totient(c[1])) for c in C) == H
        assert marks[unit] == N//H and sum(marks[c]*x[c] for c in C)==N
        omitted = [(c,x[c]) for c in C if not marks[c]]
        D = sum(w for _,w in omitted)
        rows.append((Fraction(D,N), name, N//H, D))
        if 325*D < 89*N:
            hits.append((q,N,name,N//H,omitted,D,89*N-325*D))

    counts = Counter({k:q for k in divisors(a) if k>1})
    counts[p] += (q-1)//(p-1)
    test("point stabilizer", q*a, counts, both=True)

    for t,tag in [(a,"split"),(b,"nonsplit")]:
        counts = Counter({k:1 for k in divisors(t) if k>1})
        counts[2] += t
        test(tag+" torus normalizer", 2*t, counts)

    for s in factorint(f):
        r = p**(f//s)
        # When q=r^2, PGL2(r) embeds since F_r^* consists of squares.
        # For odd extension degree the subfield subgroup is PSL2(r).
        dr = 1 if s==2 else gcd(2,r-1)
        H = r*(r*r-1)//dr
        counts = Counter({p:(r*r-1)//(p-1)})
        for t in ((r-1)//dr,(r+1)//dr):
            for k in divisors(t):
                if k>1:
                    counts[k] += H//(2*t)
        test(("PGL2" if dr==1 and p!=2 else "PSL2")+f"({r})",
             H, counts, both=(s%2==1))

    if p!=2 or f%2==0:
        test("A4",12,{2:3,3:4})
    if p!=2 and q*q%16==1:
        test("S4",24,{2:9,3:4,4:3})
    if q%5 in (0,1,4):
        test("A5",60,{2:15,3:10,5:6})

    minimum = min(row[0] for row in rows)
    if q in checks:
        assert minimum == checks[q], (q,rows)
    records.append((minimum,q,[row[1:] for row in rows if row[0]==minimum],len(rows)))

for p in primerange(2,LIMIT+1):
    q,f = p,1
    while q <= LIMIT:
        if q >= 4:
            scan(p,f,q)
        q *= p
        f += 1

print("PSL2(q) parameters:",len(records),"Dickson rows:",sum(r[3] for r in records))
print("Strict hits:",hits)
best = min(r[0] for r in records)
print("All minimizing parameters and rows:",[r for r in records if r[0]==best])
print("Ten smallest group minima:",sorted(records)[:10])

# Check the tail without assuming that testing many q proves the family.
# For q>=100 the two torus orders t are >=(q-1)/2, and each type
# contributes mass (t-j)/(2t) if j elements of that torus can fix.
# Borel: all nonidentity elements of the nonsplit torus derange.
# Dihedral: at most two elements of the opposite torus can fix.
# Exceptional: possible orders 1,2,3,4,5 give at most 10 per torus.
# Subfield r: orders divide r-1 or r+1, at most 2r per torus;
# r<=sqrt(q)<=q/10 and q/(q-1)<=100/99.
bounds = {
    "Borel": Fraction(1,2)-Fraction(1,99),
    "dihedral": Fraction(1,2)-Fraction(2,99),
    "A4/S4/A5": 1-Fraction(20,99),
    "subfield": 1-Fraction(40,99),
}
assert min(bounds.values()) > best > threshold
assert all(m >= min(bounds.values()) for m,q,_,_ in records if q>=100)
print("Uniform lower bounds for q>=100:", bounds)
print("Minimum for the whole simple PSL2 family:",best,"excess over target:",best-threshold)
```
