```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import sympy as sp

@cache
def rectangles(R, C):
    return [(0, 0)] + [(S, T) for S in range(1, 16) if S & R == S
                        for T in range(1, 16) if T & C == T]

@cache
def forest_profile(R, C):
    edges = [(i, 4+j, (1 << i) if i == j and i < 3 else 0)
             for i in range(4) if R >> i & 1
             for j in range(4) if C >> j & 1]
    profile = Counter({(0, 0): 1})
    for k in range(1, min(6, len(edges), R.bit_count()+C.bit_count()-1)+1):
        for chosen in combinations(edges, k):
            parent = list(range(8))
            mask = 0
            for i, j, bit in chosen:
                while i != parent[i]:
                    i = parent[i]
                while j != parent[j]:
                    j = parent[j]
                if i == j:
                    break
                parent[i] = j
                mask |= bit
            else:
                profile[k, mask] += 2**(k-mask.bit_count())
    return profile

def compute(params):
    products = [1]*8
    for m in range(1, 8):
        bit = m & -m
        products[m] = products[m ^ bit]*params[bit.bit_length()-1]

    @cache
    def forests(R, C):
        counts = Counter()
        for (k, m), v in forest_profile(R, C).items():
            counts[k] += v*products[m]
        return counts

    @cache
    def flags(R, C, k):
        rank = min(7, R.bit_count()+C.bit_count()+k)
        children = Counter()
        for S, T in rectangles(R, C):
            s = S.bit_count()+T.bit_count()
            for f, n in forests(R ^ S, C ^ T).items():
                for h in range(k+1):
                    if 0 < s+f+h < rank:
                        children[S, T, f+h] += n*comb(k, h)
        out = Counter({0: 1})
        for (S, T, j), n in children.items():
            bit = 1 << (S.bit_count()+T.bit_count()+j-1)
            for mask, v in flags(S, T, j).items():
                out[mask | bit] += n*v
        return out

    alpha = flags(15, 15, 0)
    sizes = list(params)+[2]*13
    n = sum(sizes)
    pairs = comb(n, 2)-sum(comb(s, 2) for s in sizes)
    assert (alpha[1], alpha[2], alpha[3]) == (n, pairs+16, 2*pairs+n)
    beta = [alpha[m] for m in range(64)]
    for i in range(6):
        for m in range(64):
            if m >> i & 1:
                beta[m] -= beta[m ^ (1 << i)]
    assert min(beta) >= 0
    gamma = [0]*4
    for m in range(32):
        if not (m & (m << 1)):
            gamma[m.bit_count()] += beta[63 ^ m]
    flags.cache_clear()
    return gamma

samples = [compute((i, i, i)) for i in range(4, 8)]
print("diagonal gamma vectors (ascending powers):", samples)
A = sp.Matrix([[1, 3*u, 3*u*u, u**3] for u in range(4)])
B = A.inv()*sp.Matrix(samples)
print("rows: coefficient cubics of e0,e1,e2,e3 at shift 4:", B.tolist())
p, q, r = 0, 4, 7
off = compute((4+p, 4+q, 4+r))
assert sp.Matrix([[1, p+q+r, p*q+p*r+q*r, p*q*r]])*B == sp.Matrix([off])
print("off-diagonal check (4,8,11):", off)

z, x, t, u = sp.symbols("z x t u")
P = [sum(B[i,j]*z**j for j in range(4)) for i in range(4)]
print("H*(4,4,4), ascending:", sp.Poly(sum(samples[0][j]*x**j*(1+x)**(6-2*j)
                                              for j in range(4)), x).all_coeffs()[::-1])
root_boxes = [sp.Poly(f,z).intervals(eps=sp.Rational(1,100000)) for f in P]
print("coefficient cubic isolations:", root_boxes)
if all(len(v) == 3 and all(m == 1 for _,m in v) for v in root_boxes):
    for j in (0,1):
        L = max(v[j][0][1] for v in root_boxes)
        U = min(v[j+1][0][0] for v in root_boxes)
        if L < U:
            for den in range(1,100001):
                sep = (sp.ceiling(U*den)-1)/sp.Integer(den)
                if L < sep:
                    print("separator:", sep, "values times denominator cubed:",
                          [sp.expand(f).subs(z,sep)*sp.denom(sep)**3 for f in P])
                    break

curve = P[0] + (t**2+t-8)*P[1] + (t**2-4)*(t-4)*P[2]
D = sp.Poly(sp.discriminant(curve,z),t)
print("curve discriminant: degree, value at 4, root count on [4,+inf):",
      D.degree(), D.eval(4), D.count_roots(4, sp.oo))
print("all real discriminant isolations:", D.intervals(eps=sp.Rational(1,1000)))
shiftD = sp.Poly(D.as_expr().subs(t,u+4),u)
print("content and primitive coefficients of D(4+u), descending:",
      shiftD.content(), shiftD.primitive()[1].all_coeffs())
```
