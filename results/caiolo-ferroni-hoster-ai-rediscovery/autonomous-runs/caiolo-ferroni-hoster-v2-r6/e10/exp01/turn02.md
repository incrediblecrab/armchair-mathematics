```python
from math import prod
from fractions import Fraction
import sympy as sp
from sympy.polys.rings import ring

R, u, v, w, t = ring("u,v,w,t", sp.ZZ)
one, zero = R.one, R.zero
active = [tuple(i for i in range(3) if a & (1 << i)) for a in range(8)]
dims = {-1: 0, 0: 1, 1: 1, 2: 1, 3: 1, 4: 2}

# Ordered widths: z ones followed by successive nonnegative increments
# above 2; t is the slack from the largest width to the field order.
def chart(z):
    m = [one]*z + [2+u, 2+u+v, 2+u+v+w][:3-z]
    q = (m[-1] if z < 3 else 2*one) + t
    def spans(I, d):
        if d == -1:
            return True
        if d == 4:
            return len(I) >= 2 or any(i >= z for i in I)
        return any(i == d or i >= z for i in I)
    types = sorted((len(I)+dims[d], a, d)
                   for a, I in enumerate(active) for d in dims if spans(I,d))
    def below(a, d, b, e):
        if b & ~a:
            return zero
        if e == d:
            return one
        if e == -1:
            return prod((q*m[i] if d == 4 else q if i == d else m[i]
                         for i in active[b]), start=one)
        if d == 4:
            return (q-2 if e == 3 else one)*prod(
                (m[i] if i == e else q for i in active[b]), start=one)
        return zero
    flags = [{0:one}]
    for j,(r,a,d) in enumerate(types[1:], 1):
        bit = 0 if r == 5 else 1 << (r-1)
        f = {}
        for k,(_,b,e) in enumerate(types[:j]):
            n = below(a,d,b,e)
            if n:
                for mask,value in flags[k].items():
                    key = mask | bit
                    f[key] = f.get(key,zero) + n*value
        flags.append(f)
    h = [flags[-1][i] for i in range(16)]
    for bit in (1,2,4,8):
        for i in range(16):
            if bit & i:
                h[i] = h[i] - h[i^bit]
    return h[15], h[14]+h[13]+h[11], h[10]

Q = sp.Symbol("Q")
for z in range(4):
    A,B,C = chart(z)
    N, D = B*B, 4*A*C
    gap = N - 2*D
    constant = (0,0,0,0)
    print("width-one wings", z, "A,B,C nonnegative coefficientwise:",
          [min(p.values()) >= 0 and p.get(constant,0) > 0 for p in (A,B,C)])
    print("B^2-8AC: terms, negative terms, minimum nonzero coefficient, constant:",
          len(gap), sum(c < 0 for c in gap.values()), min(gap.values()), gap.get(constant,0))
    if min(D.values()) > 0 and all(c >= 0 for exp,c in N.items() if exp not in D):
        lower, exp = min((Fraction(int(N.get(e,0)),int(c)), e) for e,c in D.items())
        print("certified coefficient-ratio lower bound for R:", lower,
              "at exponent", exp)
    if z == 0:
        subst = {sp.Symbol("u"):0, sp.Symbol("v"):0, sp.Symbol("w"):0,
                 sp.Symbol("t"):Q-2}
        abc = [sp.factor(p.as_expr().subs(subst)) for p in (A,B,C)]
        print("widths (2,2,2), exact A,B,C in Q:", abc)
        ratio = sp.cancel(abc[1]**2/(4*abc[0]*abc[2]))
        print("limiting R:", sp.limit(ratio,Q,sp.oo))
        for q in (5,17,61,257):
            print("diagonal check:", q, [int(p.subs(Q,q)) for p in abc])
```
