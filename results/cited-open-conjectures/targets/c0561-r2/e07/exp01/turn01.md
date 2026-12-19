```python
from math import comb
from itertools import product
from functools import lru_cache
import sympy as sp

x = sp.symbols("x")
def falling(z, r):
    return sp.prod(z-j for j in range(r))

def options(k, d, P):
    m = 2*d+3-k
    q = d+1-P.bit_count()
    blocks = {}
    for I in range(1 << k):
        for b in (0, 1):
            a = d+1+b-I.bit_count()
            lo, hi = max(0, a-m+q), min(q, a)
            for t in range(lo, hi+1):
                key = (I & P, t)
                blocks[key] = blocks.get(key, 0) | (1 << (2*I+b))
    masks = {blocks.get((R,t), 0) for R in range(1 << k) if R & ~P == 0
             for t in range(q+1)}
    mins = []
    for z in sorted(masks, key=lambda a: (a.bit_count(), a)):
        if not any(z & w == w for w in mins):
            mins.append(z)
    return tuple(mins)

def runs(a):
    ans = []
    for z in a:
        if ans and ans[-1][1] == z-1:
            ans[-1] = (ans[-1][0], z)
        else:
            ans.append((z,z))
    return ans

for k in (5, 6):
    u = -((3-k)//2)
    v = k-u
    den = falling(x,u)*falling(x+3,v)
    f = sp.Poly(falling(2*x+3,k) - (2**k-1)*den, x)
    D = 6
    while min(sp.Poly(f.as_expr().subs(x,x+D),x).all_coeffs()) < 0:
        D += 1
    print("k", k, "central-layer cutoff", D,
          "shifted numerator coeffs high->low",
          sp.Poly(f.as_expr().subs(x,x+D),x).all_coeffs(),
          "previous numerator", f.eval(D-1))
    for d in (6,2*k-1):
        print("d", d, "minimal witness counts by probe tag count",
              [len(options(k,d,(1<<p)-1)) for p in range(k+1)])

    # An upper bound from only the empty and all singleton tag probes.
    # Record counts of best surviving orbits by (tag weight, chosen bit).
    # The better bit is independent of d, since C(m,a+1)/C(m,a)
    # exceeds one exactly when 2|I|>k.
    @lru_cache(None)
    def signatures(d0):
        bans = {0}
        for P in [0]+[1<<i for i in range(k)]:
            W = options(k,d0,P)
            bans = {B|w for B in bans for w in W}
        sigs = set()
        for B in bans:
            s = [0]*(2*k+2)
            for I in range(1<<k):
                i = I.bit_count()
                pref = int(2*i>k)
                for b in (pref,1-pref):
                    if not (B >> (2*I+b)) & 1:
                        s[2*i+b] += 1
                        break
            sigs.add(tuple(s))
        return sigs

    remaining = []
    for d in range(6,D):
        m = 2*d+3-k
        weights = [comb(m,d+1+b-i) for i in range(k+1) for b in (0,1)]
        ub = max(sum(a*b for a,b in zip(s,weights))
                 for s in signatures(min(d,2*k-1)))
        if ub > comb(2*d+3,d):
            remaining.append(d)
        if d in (6,2*k-1,D-1):
            print("partial-probe upper bound", d, ub, "target", comb(2*d+3,d))
    print("d surviving partial-probe upper bound:", runs(remaining), flush=True)
```
