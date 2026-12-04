```python
from fractions import Fraction as Q
from functools import lru_cache
from math import comb

# M_z = mu'(1/2) + z*(2*mu(1/2)-1). Both restrictions at a
# shared coordinate have degree <= d; its false branch loses >=2 terms.
def envelopes(B, d):
    leaves = [[] for _ in range(B+1)]
    def disjoint(ks, left, start, loss, slope):
        leaves[len(ks)].append((slope, 1-2*loss))
        if len(ks) == B:
            return
        for k in range(start, left+1):
            p = Q(1, 2**k)
            disjoint(ks+(k,), left-k, k, loss*(1-p),
                     slope*(1-p) + 2*k*p*loss)
    disjoint((), d, 1, Q(1), Q(0))

    @lru_cache(None)
    def F(b,z):
        # On a loss, each pivotal zero needs a different minterm. On a
        # win, all pivotal ones belong to one satisfied term of size <= d.
        if z >= b or z <= -d or b == 0:
            return Q(abs(z))
        v = max([Q(abs(z))] + [a+z*m for j in range(1,b+1) for a,m in leaves[j]])
        if b >= 2:
            v = max(v, (F(b,z+1) + F(b-2,z-1))/2)
        return v
    return F

def nb(b,z):
    # E|S_tau + z|, where tau is the time of the b-th minus.
    return z + 2*sum((b-z-k)*Q(comb(k+b-1,b-1), 2**(k+b))
                     for k in range(max(0,b-z)))

B = 12
for b in range(1,B+1):
    cap = max(nb(b,-1),nb(b,1))
    print("b", b, "negative-binomial cap", cap, "need odd D <", float(cap**2))

for d in range(1,20,2):
    F = envelopes(B,d)
    print("D", d, "bounds by b (only where negative-binomial cap insufficient)")
    for b in range(1,B+1):
        cap = max(nb(b,-1),nb(b,1))
        if cap**2 > d:
            lo,hi = F(b,-1),F(b,1)
            print(b,str(lo),str(hi), "EXCLUDED" if max(lo,hi)**2 <= d else "loose")
```
