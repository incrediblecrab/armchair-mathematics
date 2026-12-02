```python
from functools import cache
from fractions import Fraction
from itertools import groupby
from math import comb, prod
import sympy as sp

ranks = (9, 13, 17)
phases = (2, 3, 8, 32, 256)
z = sp.Symbol("z")

@cache
def S(n, j):
    if j < 0 or j > n:
        return 0
    if n == 0:
        return int(j == 0)
    return j*S(n-1, j) + S(n-1, j-1)

@cache
def H(m, b, u):
    # b free blocks; u singleton unmarked blocks if zero is empty, else u=0.
    if b == 0:
        assert u == 0
        return (1,)
    h = [0]*b + [(-1)**b]
    atoms = 0
    for j in range(b):
        d = b-j
        phase = m**d
        absorbed = sum((comb(b,s) - (u if s == 1 else 0))
                       * S(b-s,j) * m**(b-s-j) for s in range(1,d+1))
        for v in range(min(u,j)+1):
            # No absorption: exactly v of the u distinguished blocks stay single.
            n = phase * comb(u,v) * sum(
                (-1)**i * comb(u-v,i) * S(b-v-i,j-v-i)
                for i in range(min(u-v,j-v)+1))
            if v == 0:
                n += absorbed
            assert n >= 0
            if not n:
                continue
            if d == 1:
                atoms += n
            # (F*)^{-1} H* = (zeta^rev)^sgn, Propositions 4.6-4.7.
            factor = (-1)**(d+1)*n
            for i, a in enumerate(H(m,j,v)):
                c = factor*a
                for t in range(i,i+d+1):
                    h[t] += c
    assert atoms == m*comb(b,2) + b-u
    assert h.pop() == 0 and h == h[::-1]
    assert h[0] == prod(1+i*m for i in range(b-1))*(1+(b-1)*m-u)
    return tuple(h)

def gamma(h):
    D = len(h)-1
    g = []
    for i in range(D//2+1):
        g.append(h[i] - sum(a*comb(D-2*j,i-j) for j,a in enumerate(g)))
    assert all(a > 0 for a in g)
    return tuple(g)

ends = {(r,m): (gamma(H(m,r,r)), gamma(H(m,r,0)))
        for r in ranks for m in phases}

# Evaluate den(t)^deg G * G(-t) entirely over Z.
def sign_at(g,t):
    v, q = g[-1], 1
    for a in reversed(g[:-1]):
        q *= t.denominator
        v = -t.numerator*v + q*a
    return (v > 0) - (v < 0)

grid = sorted({Fraction(p,q) for p in range(1,51) for q in range(1,51)}
              | {Fraction(i,16)*Fraction(2)**e for i in range(16,32)
                 for e in range(-48,41)})

def separators(gs):
    d = len(gs[0])-1
    samples = [(1,Fraction(0))]
    for t in grid:
        s = sign_at(gs[0],t)
        if s and all(sign_at(g,t) == s for g in gs[1:]):
            samples.append((s,t))
    # Leading coefficient is positive, so the sign at z=-infinity is (-1)^d.
    samples.append(((-1)**d,None))
    runs = [list(run) for _,run in groupby(samples,key=lambda item:item[0])]
    if len(runs) != d+1:
        return None
    ts = [min((t for _,t in run),key=lambda t:(t.numerator+t.denominator,t.denominator))
          for run in runs[1:-1]]
    assert len(ts) == d-1 and all(sign_at(g,t) == (-1)**i
                                  for g in gs for i,t in enumerate(ts,1))
    return ",".join(str(-t) for t in ts)

print("Benchmark gamma in ascending powers, (r,m)=(9,2), k=0 then k=r:")
print(*ends[9,2],sep="\n")
certified = 0
for r in ranks:
    common = separators([g for m in phases for g in ends[r,m]])
    if common is not None:
        print(f"r={r}, all five m: separators from 0 toward -infinity: {common}")
        certified += len(phases)*(r+1)
        continue
    for m in phases:
        a,b = ends[r,m]
        sep = separators((a,b))
        if sep is not None:
            print(f"r={r}, m={m}: separators {sep}")
            certified += r+1
            continue
        counts = []
        for k in range(r+1):
            nums = [(r-k)*c+k*e for c,e in zip(a,b)]
            assert all(n % r == 0 for n in nums)
            P = sp.Poly.from_list([n//r for n in reversed(nums)],z,domain=sp.ZZ)
            T = P.sqf_part()
            cnt = int(T.count_roots(-sp.oo,0))
            counts.append((cnt,T.degree()))
            if cnt == T.degree():
                certified += 1
            else:
                print("CANDIDATE",r,m,k,"gamma",nums,"scale",r,
                      "distinct real roots",T.count_roots(-sp.oo,sp.oo),
                      "square-free degree",T.degree())
        print(f"r={r}, m={m}: Sturm (negative distinct, square-free degree)",counts)
print("Certified parameter triples:",certified,"of",len(phases)*sum(r+1 for r in ranks))
```
