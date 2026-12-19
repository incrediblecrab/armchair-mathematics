```python
from fractions import Fraction
import numpy as np
import sympy as s

# For each prescribed J=(j,j+1,j+2), exhaust the only prime interval
# in which its Frobenius score could cover every nonresidue:
# j+2 <= m <= cap(j). Include bad-reduction primes rather than skipping any.
jmax = 2700
def cap(j):
    return j//2 + (j+1)//2 + (j+2)//2

pmax = 2*cap(jmax)+1
assert pmax == 8103 and 3*pmax**3 < 2**63
bands = (31, 127, 511, 2048, 4096, pmax)
stats = {hi: [0, 0, Fraction(-1), []] for hi in bands}
short = {j: [] for j in range(2, 23)}
attained = np.zeros(jmax+1, dtype=np.int64)
atleastone = set()

def check(p, j, expected):
    m = (p-1)//2
    roots = {r: [] for r in range(j, j+3)}
    survivor = None
    inverses = [0, 1]
    for n in range(2, m+1):
        inverses.append(-(p//n)*inverses[p % n] % p)
    for c in range(2, p):
        if pow(c, m, p) != p-1:
            continue
        a = b = w = 1
        for r in range(2, (m if survivor is None else j+2)+1):
            a, b = b, (((2*r-1)*(1 if r % 2 else c)*b - (r-1)*a)*inverses[r]) % p
            if r in roots and not b:
                roots[r].append(c)
            if survivor is None:
                w = w*b % p
        if survivor is None and w:
            survivor = c, w
    union = set().union(*roots.values())
    assert len(union) == sum(map(len, roots.values())) == expected
    return (roots if expected <= 15 else {r: len(v) for r,v in roots.items()}), survivor

for pp in s.primerange(3, pmax+1):
    p = int(pp)
    m = (p-1)//2
    last = min(m, jmax+2)
    if last < 4 or cap(last-2) < m:
        continue
    residues = np.arange(1, m+1, dtype=np.int64)
    nonsquare = np.ones(p, dtype=bool)
    nonsquare[0] = False
    nonsquare[(residues*residues) % p] = False
    c = np.flatnonzero(nonsquare).astype(np.int64)
    assert c.size == m
    a = np.ones_like(c)
    b = a.copy()
    prev2 = prev = 0
    hi = next(h for h in bands if p <= h)
    record = stats[hi]
    record[0] += 1
    best_at_p = -1
    js = []
    for r in range(2, last+1):
        u = (2*r-1) * b
        if r % 2 == 0:
            u *= c
        u -= ((r-1)**2)*a
        np.remainder(u, p, out=u)
        a, b = b, u  # b = r! Q_r(c)
        h = m - np.count_nonzero(b)
        j = r-2
        if j >= 2 and cap(j) >= m:
            # Zeros at distance 1 force a zero at rank 0 by backwards
            # recurrence; distance 2 then forces adjacent zeros since c!=0.
            T = prev2 + prev + h
            assert T <= m
            if T == m:
                print("FULL WINDOW CERTIFICATE p,j,rank:roots:", p, j, check(p,j,T), flush=True)
                raise SystemExit
            record[1] += 1
            atleastone.add(j)
            attained[j] = max(attained[j], T)
            if j in short:
                short[j].append((T,p))
            if T > best_at_p:
                best_at_p, js = T, [j]
            elif T == best_at_p:
                js.append(j)
        prev2, prev = prev, h
    ratio = Fraction(best_at_p, m)
    if ratio > record[2]:
        record[2], record[3] = ratio, []
    if ratio == record[2]:
        record[3].extend((p,j,best_at_p,m) for j in js)

print("Starting ranks covered, with nonempty eligible prime interval, total prime-window pairs:",
      jmax-1, len(atleastone), sum(row[1] for row in stats.values()))
print("j, global Frobenius maximum, largest T at m<=capacity, eligible primes, first maximizing there:")
for j, vals in short.items():
    peak = max((t for t,p in vals), default=None)
    print(j, cap(j)-int(j in (6,7)), peak, len(vals), next((p for t,p in vals if t==peak), None))
for hi,(np_,nw,ratio,rows) in stats.items():
    p,j,T,m = rows[0]
    print("band upper endpoint, eligible primes, pairs, best T/m, #ties, first (p,j,T,m):",
          hi,np_,nw,ratio,len(rows),rows[0],flush=True)
    print("independent window roots (counts if T>15), all-rank (c,W):", check(p,j,T),flush=True)
```
