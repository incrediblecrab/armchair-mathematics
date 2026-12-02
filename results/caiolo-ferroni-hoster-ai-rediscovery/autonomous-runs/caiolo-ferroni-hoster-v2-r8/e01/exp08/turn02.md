```python
from functools import cache
from itertools import product
from math import comb

@cache
def G(n, k, q):
    if k == 0 or k == n:
        return 1
    return G(n-1, k-1, q) + q**k * G(n-1, k, q)

@cache
def layout(d):
    proper = [t for t in product(range(2), range(d+1), range(d+1))
              if 1 <= sum(t) <= 6 and not (d == 3 and t == (1,0,0))]
    types = sorted(proper, key=sum) + [(1,d,d)]
    return [[(l, 1 << (sum(t)-1), t) for l,t in enumerate(types[:k])
             if all(i <= a for i,a in zip(t,T))] for k,T in enumerate(types)], types

def gamma(d,q,s):
    below, types = layout(d)
    flags = []
    for k,(e,a,b) in enumerate(types):
        r = 7 if k == len(types)-1 else e+a+b
        f = [1] + [0]*((1 << (r-1))-1)
        for l,bit,(h,i,j) in below[k]:
            n = G(a,i,q)*G(b,j,s)
            if e != h:
                n *= q**i*s**j
            for m,c in enumerate(flags[l]):
                f[bit+m] += n*c
        flags.append(f)
    beta = flags[-1][:]
    for bit in (1,2,4,8,16,32):
        for m in range(64):
            if m & bit:
                beta[m] -= beta[m^bit]
    g = [0]*4
    for m in range(32):
        if not (m & (m<<1)):
            g[m.bit_count()] += beta[63^m]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d + 18*a*b*c*d - 27*a*a*d*d

def differences(row):
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    return out

for d in (3,4):
    print("deletion" if d == 3 else "truncation", flush=True)
    for q,s in ((2,2),(2,4),(4,16)):
        g = gamma(d,q,s)
        print((q,s), "gamma", g, "disc", disc(g), flush=True)

    bases = (2,3,4,5,7,8,9,16) if d == 3 else (2,4,8,16,32,64)
    slices = [(q,q**k) for q in bases for k in (1,2,3,4,8,16,32)]
    bad = [(q,s,g,disc(g)) for q,s in slices
           if (disc(g := gamma(d,q,s)) <= 0 or min(g) <= 0)]
    print("actual field slices:", len(slices), "exceptions:", bad[:1], flush=True)

    # Every flag multiplicity has q-degree <= B: at each downward
    # step its degree is bounded by the decrease of binom(a,2)+e*a.
    # Likewise for s. The discriminant is quartic in the gammas.
    # In q=2+u, s=2+u+v its (u,v) degree bounds are (8B,4B).
    B = comb(d+1,2)
    rows = [differences([disc(gamma(d,2+u,2+u+v)) for v in range(4*B+1)])
            for u in range(8*B+1)]
    C = {(i,j):c for j,col in enumerate(zip(*rows))
         for i,c in enumerate(differences(list(col))) if c}
    # Exact Newton expansion: D = sum C[i,j]*binom(u,i)*binom(v,j).
    u,v = 8*B+3,4*B+5
    assert sum(c*comb(u,i)*comb(v,j) for (i,j),c in C.items()) == disc(gamma(d,2+u,2+u+v))
    negative = [(i,j,c) for (i,j),c in C.items() if c < 0]
    print("Newton coefficients: nonzero", len(C), "negative", len(negative),
          "constant", C.get((0,0),0), "minimum nonzero", min(C.values()),
          "first negative", negative[:1], flush=True)
```
