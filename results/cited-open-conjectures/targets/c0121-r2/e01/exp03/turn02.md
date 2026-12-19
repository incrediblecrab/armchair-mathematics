```python
from math import comb, gcd
from functools import reduce, lru_cache
from collections import Counter
import sympy as sp

# Stronger diagnostic on the same S: exact real-root counts, broken down by
# d=u-v-A, where the factorial ratio (A-i+j)!/(u-v-i+j)! changes character.
N = 6
z = sp.Symbol("z")
w = (3**(3*N)).bit_length()
Z = 1 << w
mask = Z-1

@lru_cache(None)
def nonreal(row):
    p = sp.Poly.from_list(list(reversed(row)), z, domain=sp.ZZ)
    if p.degree() < 2:
        return 0
    return sum(int(mult)*(f.degree()-int(f.count_roots(-sp.oo, 0)))
               for f,mult in p.sqf_list()[1])

def run():
    counts = Counter()
    failures = {}
    seen = set()
    for A in range(N+1):
        ab = {(i,0): comb(A,i)*Z**i*(1+Z)**(A-i) for i in range(A+1)}
        for B in range(N+1):
            abc = ab
            for C in range(N+1):
                for (u,v), s in abc.items():
                    lo = ((s & -s).bit_length()-1)//w
                    t = s >> (lo*w)
                    row = []
                    while t:
                        row.append(t & mask)
                        t >>= w
                    g = reduce(gcd, row)
                    primitive = tuple(x//g for x in row)
                    key = min(primitive, primitive[::-1])
                    bad = nonreal(key)
                    sign = (u-v>A)-(u-v<A)
                    counts[sign, bool(bad)] += 1
                    seen.add(key)
                    if bad:
                        datum = (len(row), A+B+C, A,B,C,u,v,lo,row,bad)
                        if sign not in failures or datum < failures[sign]:
                            failures[sign] = datum
                if C<N:
                    nxt = abc.copy()
                    for (u,v),s in abc.items():
                        k = (u,v+1)
                        nxt[k] = nxt.get(k,0) + s*(1+Z)
                    abc = nxt
            if B<N:
                nxt = ab.copy()
                for (u,v),s in ab.items():
                    for k in ((u+1,v),(u+1,v+1)):
                        nxt[k] = nxt.get(k,0)+s
                ab = nxt
    print("counts by (sign of u-v-A, has nonreal root):", sorted(counts.items()))
    print("distinct primitive rows up to reversal:", len(seen))
    print("smallest nonreal examples (length,total,A,B,C,u,v,lo,S,nonreal count):", failures)

run()
```
