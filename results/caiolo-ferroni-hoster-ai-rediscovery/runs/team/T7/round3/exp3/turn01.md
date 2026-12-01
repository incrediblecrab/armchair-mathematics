```python
from itertools import product
from math import comb, factorial, prod
from fractions import Fraction
from sympy.polys.rings import ring
from sympy import QQ

cap = (2, 3, 4)
types = sorted((v for v in product(*(range(k+1) for k in cap)) if sum(v) < 8), key=sum)
grid = list(product(range(2), range(3), range(4)))
ranks = range(5, 9)

def specialize(point):
    n = tuple(k+1+p for k, p in zip(cap, point))

    def multiplicity(w, v):
        if any(i > j for i, j in zip(w, v)):
            return 0
        return prod(1 if i == k else comb(N if j == k else j, i)
                    for i, j, k, N in zip(w, v, cap, n))

    F = {}
    def recurrence(v, rank, top=False):
        # At the truncated top, Prop. 4.7 cancels the last shift of Prop. 4.6.
        h = [0] * (rank + 1 - int(top))
        for w, fw in F.items():
            gap = rank - sum(w)
            if gap <= 0:
                continue
            weight = (-1)**(gap+1) * multiplicity(w, v)
            for i, z in enumerate(fw):
                for j in range(gap + 1 - int(top)):
                    h[i+j] += weight*z
        return h

    for v in types:
        F[v] = recurrence(v, sum(v)) if sum(v) else [1]
    result = {}
    for r in ranks:
        h = recurrence(cap, r, top=True)
        assert h == h[::-1]
        # Independent constant-term check: truncate the product Whitney numbers.
        mu_sum = sum((-1)**sum(v) *
                     prod(comb(N-1, k-1) if i == k else comb(N, i)
                          for i, k, N in zip(v, cap, n))
                     for v in types if sum(v) < r)
        assert h[0] == (-1)**(r+1)*mu_sum
        g = []
        residual = h.copy()
        for i in range((r-1)//2+1):
            g.append(residual[i])
            for j in range(r-2*i):
                residual[i+j] -= g[-1]*comb(r-1-2*i, j)
        assert not any(residual)
        result[r] = (h, g)
    return result

R, a, b, c = ring("a,b,c", QQ)
def binpoly(x, m):
    return prod((x-j for j in range(m)), start=R.one)*QQ(1, factorial(m))

basis = {v: prod(binpoly(x, j) for x, j in zip((a,b,c), v)) for v in grid}
samples = {v: specialize(v) for v in grid}
hold = (4, 7, 9)
extra = specialize(hold)
origin = (0,0,0)

def interpolate(values):
    out = R.zero
    for v in grid:
        diff = sum((-1)**(sum(v)-sum(w))*prod(comb(i,j) for i,j in zip(v,w))*values[w]
                   for w in product(*(range(i+1) for i in v)))
        out += diff*basis[v]
    return out

def evaluate(P, v):
    return sum(z*prod(x**i for x,i in zip(v,e)) for e,z in P.items())

def discriminant(g):
    A,B,C = g[:3]
    if len(g) == 3:
        return B**2-4*A*C
    D = g[3]
    return B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D

for r in ranks:
    h0, g0 = samples[origin][r]
    g = [interpolate({v: samples[v][r][1][i] for v in grid}) for i in range(len(g0))]
    assert [evaluate(P, hold) for P in g] == extra[r][1]
    delta = discriminant(g)
    assert delta.get(origin,0) == discriminant(g0)
    print("rank", r, "origin H*", h0, "origin gamma", g0)
    print("gamma: (number of monomials, minimum nonzero coefficient)",
          [(len(P), str(min(P.values()))) for P in g])
    print("discriminant: multidegree", tuple(max(e[i] for e in delta) for i in range(3)),
          "monomials",len(delta),"negative",sum(z<0 for z in delta.values()),
          "minimum nonzero",str(min(delta.values())),"constant",str(delta.get(origin,0)))

    # Seek short, parameter-independent sign certificates as well.
    fractions = sorted({Fraction(i,j) for i in range(1,33) for j in range(1,33)},
                       key=lambda f:(max(f.numerator,f.denominator),f.numerator+f.denominator))
    last = Fraction(0)
    for k in range(1,len(g)-1):
        for f in fractions:
            if f <= last:
                continue
            p,q = f.numerator,f.denominator
            S = sum(((-1)**k*(-p)**i*q**(len(g)-1-i)*P for i,P in enumerate(g)), R.zero)
            if S.get(origin,0)>0 and all(z>=0 for z in S.values()):
                print("uniform sign at",str(-f),"=",(-1)**k,
                      "scaled signed constant",str(S[origin]),"terms",len(S))
                last = f
                break
        else:
            print("no monomial-sign separator found at step",k)
            break
```

