```python
from itertools import combinations, product
from math import comb, gcd, lcm, prod
import sympy as S

t, y = S.symbols("t y")
Q = [(0, 0, 0, 1)] + [
    tuple(a - int(i == j) for j in range(3)) + (-1,)
    for i in range(3) for a in (0, 1)
]
R = [tuple(2 * int(i == j) for j in range(10)) for i in range(10)]
assert all(sum(v[:5]) % 2 == sum(v[5:]) % 2 == 0 and sum(v) == 2 for v in R)
print("join dimension:", S.Matrix([v + (1,) for v in Q]).rank() + S.Matrix(R).rank() - 1)

def cycles(p):
    seen, ans = set(), []
    for i in range(len(p)):
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            ans.append(c)
    return ans

def facets(vertices, d):
    rows = [v + (1,) for v in vertices]
    assert S.Matrix(rows).rank() == d + 1
    out = set()
    for I in combinations(rows, d):
        ns = S.Matrix(I).nullspace()
        if len(ns) != 1:
            continue
        v = ns[0]
        den = lcm(*(int(x.q) for x in v))
        n = tuple(int(den*x) for x in v)
        vals = [sum(a*b for a,b in zip(n,r)) for r in rows]
        if max(vals) <= 0:
            n = tuple(-x for x in n)
        elif min(vals) < 0:
            continue
        h = gcd(*n)
        out.add(tuple(x//h for x in n))
    return out

def q_numerator(p):
    cs = cycles(p)
    d = len(cs) + 1
    D = lcm(*(len(c) for c in cs))
    # D times the orbit averages, in coordinates for the actual fixed lattice.
    W = sorted({tuple(sum(v[i] for i in c)*(D//len(c)) for c in cs)
                + (D*v[3],) for v in Q})
    F = facets(W, d)
    N = []
    for k in range(D*(d+1)):
        N.append(sum(all(D*sum(a*b for a,b in zip(n[:-1],x)) + k*n[-1] >= 0
                         for n in F)
                     for x in product(range(-k,k+1), repeat=d)))
    # Ehrhart on each residue mod D has degree <= d. Its (d+1)st
    # difference vanishes, so this is the entire rational series numerator.
    H = sum(t**k * sum((-1)**j * comb(d+1,j) * N[k-j*D]
                        for j in range(k//D+1)) for k in range(len(N)))
    det = (1-t)**2 * prod(1-t**len(c) for c in cs)
    return S.Poly(S.cancel(det*H/(1-t**D)**(d+1)), t, domain=S.ZZ), N

def r_numerator(p, j):
    swap = sum(p[a] > p[b] for a,b in combinations(range(3),2)) % 2
    perm = [5*((i//5)^swap) + (i%5+j)%5 for i in range(10)]
    cs = cycles(perm)
    # y counts total coordinate sum, so t=y^2. A fixed orthant point
    # has one nonnegative coordinate per cycle. Project onto even sums
    # in BOTH blocks with a sign filter, then multiply by the determinant.
    H = 0
    for a,b in product((1,-1), repeat=2):
        terms = []
        for c in cs:
            phase = prod(a if i < 5 else b for i in c)
            # (1-y^(2|c|))/(1-phase*y^|c|) = 1+phase*y^|c|
            terms.append(1+phase*y**len(c))
        H += prod(terms)
    H = S.Poly(H.expand()/4, y, domain=S.ZZ)
    assert all(k % 2 == 0 for (k,), v in H.terms())
    return S.Poly(sum(v*t**(k//2) for (k,),v in H.terms()), t)

def coeffs(f):
    return [int(f.nth(i)) for i in range(f.degree()+1)]

reps = [(0,1,2), (1,0,2), (1,2,0)]
chars = []
for p in reps:
    A, N = q_numerator(p)
    B = [r_numerator(p,j) for j in range(5)]
    assert all(b == B[1] for b in B[1:])
    print("p:", p, "fixed counts Q:", N, "A:", coeffs(A),
          "B at 1,z:", coeffs(B[0]), coeffs(B[1]))
    chars.append([A*b for b in B])  # direct product cone, additive height

sizes = [1,3,2]
irr = [(1,1,1), (1,-1,1), (2,0,-1)]
top = max(f.degree() for row in chars for f in row)
for trivial in [True, False]:
    mult = []
    for k in range(top+1):
        col = [row[0].nth(k) + (4 if trivial else -1)*row[1].nth(k)
               for row in chars]
        nums = [sum(a*b*c for a,b,c in zip(sizes,ch,col)) for ch in irr]
        assert all(n % 30 == 0 for n in nums)
        mult.append(tuple(int(n//30) for n in nums))
    print("C5 character", "trivial" if trivial else "each nontrivial",
          "degree-by-degree (triv,sign,std):", mult)
vol = [row[1].eval(1) for row in chars]
print("volume at (g,z):", vol, "sign inner product:",
      sum(a*b*c for a,b,c in zip(sizes,irr[1],vol))/6)
```
