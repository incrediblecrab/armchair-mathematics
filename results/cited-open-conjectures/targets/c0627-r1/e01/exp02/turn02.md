```python
from itertools import product
from math import comb
from collections import Counter
import numpy as np

# Starting profile: use exactly nine copies of the second right shift
# (shift indices 0,1,2), and no other defects. Its sum depends only on v mod 3.
q, L = 27, 135
m = (9, 9, 26, 26, 26)
assert 2*sum(m) + 26+26+21 == 265
def axis_poly(cap, residue):
    a = [0]*(2*cap+1)
    for p in range(cap+1):
        for n in range(cap+1):
            if (p-n-residue) % 27 == 0:
                a[p+n] += comb(cap,p)*comb(cap,n)
    return [(j,c) for j,c in enumerate(a) if c]

polys = {(cap,z): axis_poly(cap,z) for cap in set(m) for z in (0,9,18)}
counts = []
for tail in product(range(3), repeat=4):
    v = (1,)+tail
    w = v[-2:]+v[:-2]
    ways = [1]+[0]*126
    for cap,a in zip(m,w):
        nxt = [0]*127
        for j,c in polys[cap,(-9*a)%27]:
            for i in range(127-j):
                nxt[i+j] += c*ways[i]
        ways = nxt
    counts.append((comb(21,9)*ways[126],v))
print("three shifts: vectors certified by the fixed triple (0,0,9):",
      sum(n>0 for n,v in counts)*9**4, "of", 27**4)
print("exact min/max indexed witness counts with that triple, and residue representatives:",
      min(counts), max(counts), flush=True)

# Two signed diagonals: arbitrary entries on all but the first coordinate.
# Exhaust all signed caps <q and all second-coordinate coefficients x,y.
# Axes 3..r have full caps. For ANY residues on h full axes there is an
# even-length lift of L1 norm <= H. Indeed, take nearest lifts; if odd,
# flip a largest nonzero magnitude u. The new norm is <= q+(h-2)*u.
def packed(bits):
    return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")

def two(q,r):
    L = r*q
    h = r-2
    H = q+(h-2)*(q//2)
    H -= H%2
    first_miss = None
    tested = missed = 0
    by_m = []
    for m2 in range(q):
        M = 1+m2+h*(q-1)
        T = 2*L-r-2*M
        caps = [(p,b,s,T-p-b-s) for p,b,s in product(range(q),repeat=3)
                if 0 <= T-p-b-s < q]
        if not caps:
            continue
        p,b,s,t = np.array(caps,dtype=int).T
        full = (1<<len(caps))-1
        moves = []
        for i,j in product(range(1-q,q),repeat=2):
            z1 = (-(q//2)*(i+j)+q//2)%q-q//2
            if abs(z1)>1:
                continue
            valid = (i<=p)&(-i<=b)&(j<=s)&(-j<=t)
            if not np.any(valid):
                continue
            C = abs(i)+abs(j)
            J = (np.minimum(p-max(i,0), b-max(-i,0)) +
                 np.minimum(s-max(j,0), t-max(-j,0)))
            limit = np.minimum(L-C, C+2*J+2*M-L)
            cover = []
            for residue in range(q):
                cost = min((abs(z1)+abs(z2) for z2 in (residue,residue-q)
                            if abs(z2)<=m2 and (C+z1+z2-L)%2==0),
                           default=10**6)
                cover.append(packed(valid & (H+cost<=limit)))
            if any(cover):
                moves.append((i,j,cover))
        bad = 0
        for x,y in product(range(q),repeat=2):
            covered = 0
            for i,j,cover in moves:
                covered |= cover[(-i*x-j*y)%q]
                if covered==full:
                    break
            missing = full ^ covered
            bad += missing.bit_count()
            if missing and first_miss is None:
                low = (missing & -missing).bit_length()-1
                first_miss = (m2,x,y,caps[low])
        tested += q*q*len(caps)
        missed += bad
        by_m.append((m2,bad))
    print("two diagonals q,r =",q,r,
          "thin-coordinate/cap profiles:",tested,
          "certified for ALL thick-coordinate entries:",tested-missed,
          "uncertified by m2:",by_m,"first uncertified:",first_miss,flush=True)

two(9,5)
two(9,7)
```
