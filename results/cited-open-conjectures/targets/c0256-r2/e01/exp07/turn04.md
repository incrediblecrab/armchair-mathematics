```python
from math import gcd
import numpy as np

# Cover the exceptional slopes simultaneously for all k >= 3.
# Write 3*q*d = ell*m + E, 1 <= q <= 16, |E| < 7*q.
# Dividing out gcd(q,ell) also divides E. E=0 is impossible for a
# unit d because m > 3*q. The recurrence for m is m' = 64*m + 21.
m0 = (2**20 - 1)//3
G, L, S = 32, 1024, 32
boxes = np.array([(b,u,v) for b in range(G)
                  for u in range(G) for v in range(u,G)])
b,u,v = boxes.T
full = (1 << len(b)) - 1
M = []
for w in range(G):
    row = []
    for r in range(3):
        good = np.ones(len(b), dtype=bool)
        for carry in (0,1):
            t = (w+b+carry) % G
            lo = (t > u).astype(int) + (t > v)
            hi = (t >= u).astype(int) + (t >= v)
            for f in range(3):
                keep = ((r-f)%3 == 1) | (((r-f)%3 == 2) & (8*t >= G))
                good &= (f < lo) | (f > hi) | keep
        row.append(int.from_bytes(np.packbits(good,bitorder="little"),"little"))
    M.append(row)

# A proposed phase center lies in fine bin w. Its error will be <1/L.
table = []
for w in range(L):
    for r in range(3):
        val = full
        for a in range((w-1)*G//L, (w+1)*G//L+1):
            val &= M[a%G][r]
        table.append(val)
assert L % G == 0

def possible_types(q):
    Q = 3*q
    orbit = set()
    a = m0 % Q
    while a not in orbit:
        orbit.add(a)
        a = (64*a + 21) % Q
    for ell in range(Q+1):
        if gcd(ell,q) != 1:
            continue
        residues = {-ell*a % Q for a in orbit}
        for E in range(-7*q+1, 7*q):
            if (not E or E%Q not in residues or
                (ell==0 and E<0) or (ell==Q and E>0)):
                continue
            yield ell,E

total = failed = unresolved_boxes = worst = 0
examples = []
for q in range(1,17):
    Q = 3*q
    # Pick x nearest to m*gamma in a specified residue class R mod Q,
    # gamma=(2*i+1)/(2*S). Then |x-m*gamma| <= Q/2.
    # All samples are away from wrap boundaries: j*gamma/3 differs
    # from an integer by >= 1/(6*S), for j=1,2,3.
    den = 2*S
    idx = np.random.default_rng(20261202+q).permutation(3*S*Q)
    R = idx % Q
    odd = 2*(idx//Q)+1
    assert 6*S*3*(Q+2) < 2*(3*m0+1)
    U, V, rows = [], [], []
    for j in (1,2,3):
        c = j*odd//(3*den)
        C = j*R-c
        U.append(den*C)
        V.append(j*odd)
        rows.append(C%3)
    # For y=j*x-c*N, its phase dy/m mod 1 has center
    # [ell*(j*R-c) + E*j*gamma]/Q. Its error is bounded by
    # |E|*(3*Q/2+2)/(Q*m).
    assert L*(7*q-1)*(3*Q+4) < 2*Q*m0
    qtotal = qfailed = 0
    for ell,E in possible_types(q):
        qtotal += 1
        ids = [(3*((L*(ell*a+E*z)//(Q*den))%L)+r).tolist()
               for a,z,r in zip(U,V,rows)]
        live = full
        for count,(i,j,l) in enumerate(zip(*ids),1):
            live &= ~(table[i] & table[j] & table[l])
            if not live:
                worst = max(worst,count)
                break
        if live:
            qfailed += 1
            unresolved_boxes += live.bit_count()
            if len(examples)<30:
                examples.append((q,ell,E,live.bit_count()))
    total += qtotal
    failed += qfailed
    print("q, slope types, unresolved types:",q,qtotal,qfailed,flush=True)
print("G,L,S,m_lower_bound:",G,L,S,m0)
print("total types, failed types, unresolved type-boxes, longest successful prefix:",
      total,failed,unresolved_boxes,worst)
print("first failures (q,ell,E,boxes):",examples)
```
