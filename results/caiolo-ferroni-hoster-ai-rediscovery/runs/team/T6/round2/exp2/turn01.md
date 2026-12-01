```python
from fractions import Fraction as Q
from itertools import product
from math import comb
from collections import Counter
from sympy.solvers.simplex import linprog

def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def seed(r, m, k):
    d = r - 1
    n = 7 + m + k
    E = (1 << n) - 1
    U = (1 << m) - 1
    fs = []
    for z in range(128):
        span = {0}
        for b in bits(z):
            v = b.bit_length()  # the seven distinct nonzero binary triples
            span |= {w ^ v for w in span}
        fs.append((len(span).bit_length()-1, sum(1 << (w-1) for w in span if w)))
    def typ(z):
        return fs[z & 127][0], min(2, ((z >> 7) & U).bit_count()), (z >> (7+m)).bit_count()
    def closure(z):
        u = (z >> 7) & U
        return fs[z & 127][1] | ((U if u.bit_count() >= 2 else u) << 7) | ((z >> (7+m)) << (7+m))
    rk = [sum(typ(z)) for z in range(E+1)]
    cl = [closure(z) for z in range(E+1)]
    # need[z] is the union of z and all required lower closures for subsets of z.
    need = [0]*(E+1)
    for z in range(1, E+1):
        need[z] = cl[z] if rk[z] < d else z
        if rk[z] >= d:
            for b in bits(z):
                need[z] |= need[z ^ b]
    blocks = [z for z in range(E) if rk[z] >= d and need[z] == z]
    assert blocks == [z for z in range(E) if rk[z] >= d and cl[z] == z]
    low = sorted((z for z in range(E) if cl[z] == z and rk[z] < d), key=rk.__getitem__)
    rows = [z for z in blocks if rk[z] == d]
    big = [z for z in blocks if rk[z] > d]
    bases = [z for z in range(E) if z.bit_count() == rk[z] == d]
    assert {cl[B] for B in bases} == set(rows)
    assert all((B & H == B) == (cl[B] & H == cl[B]) for B in bases for H in blocks)

    # Prop. 4.6, ordinary x-coefficients of F*, then triangular gamma conversion.
    P = {0:(1,)}
    def augmented(h, j):
        p = [0]*(j+1)
        for z in low:
            if z == h or z & h != z:
                continue
            gap = j-rk[z]
            sign = 1 if gap % 2 else -1
            for i, v in enumerate(P[z]):
                for e in range(gap+1):
                    p[i+e] += sign*v
        assert p == p[::-1]
        return tuple(p)
    for h in low[1:]:
        P[h] = augmented(h, rk[h])
    def gamma(p):
        j = len(p)-1
        g = []
        for i in range(j//2+1):
            g.append(p[i]-sum(v*comb(j-2*l, i-l) for l,v in enumerate(g)))
        return tuple(g)
    A = {h:gamma(augmented(h,d)) for h in blocks+[E]}
    G = tuple(sum(A[h][i] for h in rows)-A[E][i] for i in range(3))
    # Independent check of the starting cover by flag inversion (Theorem 4.9).
    chains = {0:Counter({0:1})}
    for h in low[1:] + rows:
        bit = 1 << (rk[h]-1)
        acc = Counter()
        for z, counts in chains.items():
            if z & h == z:
                for mask, v in counts.items():
                    acc[bit | mask] += v
        chains[h] = acc
    full = (1 << d)-1
    beta = [sum(v.get(S,0) for v in chains.values()) for S in range(full+1)]
    for b in bits(full):
        for S in range(full+1):
            if S & b:
                beta[S] -= beta[S ^ b]
    assert G == tuple(sum(beta[full ^ S] for S in range(1 << (d-1))
                          if not S & (S << 1) and S.bit_count() == j) for j in range(3))
    below = {h:[f for f in rows if f & h == f] for h in big}
    change = {h:tuple(A[h][i]-sum(A[f][i] for f in below[h]) for i in range(3))
              for h in big}
    return G, rows, big, below, change, typ, len(bases)

def verify_cut(G, rows, big, below, change, typ, s):
    p,q = s.numerator,s.denominator
    def val(v):
        a,b,c = v
        return q*q*a + p*q*b + p*p*c
    # Any packing of larger blocks extends uniquely by adding the uncovered rows.
    # Row capacities are summed by type; no invariance is imposed on the packing.
    cap = Counter(map(typ, rows))
    ct = Counter(map(typ, big))
    signatures = {}
    for h in big:
        v = (Counter(map(typ, below[h])), val(change[h]))
        assert signatures.setdefault(typ(h), v) == v
    T, J = sorted(cap), sorted(ct)
    limits = [cap[t] for t in T] + [ct[j] for j in J]
    cols = [[signatures[j][0][t] for t in T] + [int(i == j) for i in J] for j in J]
    gains = [signatures[j][1] for j in J]
    # Rational dual certificate: nonnegative prices dominate each possible merge gain.
    _, y = linprog(limits, [[-x for x in col] for col in cols], [-g for g in gains])
    y = [Q(int(v.p),int(v.q)) if hasattr(v,'p') else Q(v) for v in y]
    assert min(y) >= 0 and all(sum(x*v for x,v in zip(col,y)) >= g for col,g in zip(cols,gains))
    return (val(G) + sum(a*b for a,b in zip(limits,y)))/(q*q)

for r,m,k in product((5,6),(3,4),(1,2)):
    G, rows, big, below, change, typ, nb = seed(r,m,k)
    a,b,c = G
    assert min(G)>0 and b*b>4*a*c
    s = Q(-b,2*c)
    vtx = verify_cut(G,rows,big,below,change,typ,s)
    shared = verify_cut(G,rows,big,below,change,typ,Q(-1,4))
    print((r,m,k), "bases/rows/optional", (nb,len(rows),len(big)), "canonical Gamma", G,
          "cut s", s, "certified upper Gamma(s)", vtx, "upper Gamma(-1/4)", shared, flush=True)
```
