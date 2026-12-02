```python
from itertools import product
from math import comb, factorial, gcd, prod
from functools import reduce
from collections import Counter
import sympy as sp

c = [0 if S == 0 else 4 if S.bit_count() == 1 else
     6 if S.bit_count() == 2 and S != 12 else 8 for S in range(16)]
assert all(c[S] + c[T] >= c[S & T] + c[S | T]
           for S in range(16) for T in range(16))
def rank(a):
    return min(c[S] + sum(a[i] for i in range(4) if not (S >> i) & 1)
               for S in range(16))

ranks = {a: rank(a) for a in product(range(5), repeat=4)}
flats = sorted((a for a, r in ranks.items()
                if all(a[i] == 4 or ranks[a[:i] + (a[i]+1,) + a[i+1:]] > r
                       for i in range(4))), key=lambda a: (ranks[a], a))
rs = [ranks[a] for a in flats]
print("Flat types by rank:", sorted(Counter(rs).items()))
pred = []
for j, a in enumerate(flats):
    pred.append([(i, rs[i], *(5*h+k for h,k in zip(a,b)))
                 for i,b in enumerate(flats[:j]) if all(k <= h for h,k in zip(a,b))])

def weights(s):
    return [comb(h if h < 4 else s, k) if k < 4 else int(h == 4)
            for h in range(5) for k in range(5)]

def solve(m,n):
    M,N = weights(m),weights(n)
    F = [[1]]
    for j in range(1,len(flats)):
        r = rs[j]
        rows = [[0]*(q+1) for q in range(r)]
        for i,q,k,l,p,s in pred[j]:
            w = M[k]*M[l]*N[p]*N[s]
            if (r-q) % 2 == 0:
                w = -w
            row = rows[q]
            for h,v in enumerate(F[i]):
                row[h] += w*v
        f = [0]*(r+1)
        for q,row in enumerate(rows):
            for h,v in enumerate(row):
                for k in range(r-q+1):
                    f[h+k] += v
        F.append(f)
    # F = D^{-1}, D_ab = (-1)^d(1+x+...+x^d);
    # H* = F B, B_ab = (-x)^d, from the sign-twisted reverse kernel.
    h = F[-1].copy()
    for q,row in enumerate(rows):
        for k,v in enumerate(row):
            h[k+8-q] -= v
    assert h.pop() == 0 and h == h[::-1]
    rem = h.copy()
    g = []
    for i in range(4):
        g.append(rem[i])
        for k in range(8-2*i):
            rem[i+k] -= g[i]*comb(7-2*i,k)
    assert not any(rem)
    return tuple(g)

def diffs(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return out

# Each chain multiplicity contains at most one variable binomial per block:
# only the first downward step from full to partial contributes one.
# Thus each gamma coefficient has degree <= 6 separately in m and n.
grid = [[solve(m,n) for n in range(4,11)] for m in range(4,11)]
G = []
for k in range(4):
    rows = [diffs([g[k] for g in row]) for row in grid]
    G.append([list(row) for row in zip(*(diffs(list(col)) for col in zip(*rows)))])
def evaluate(m,n):
    return tuple(sum(t[i][j]*comb(m-4,i)*comb(n-4,j)
                     for i in range(7) for j in range(7)) for t in G)
for m,n in [(4,4),(4,31),(29,4),(17,23)]:
    g = evaluate(m,n)
    assert g == solve(m,n)
    print("m,n,gamma:", m,n,g)
print("m=4 slice; rows gamma0..3, columns binom(n-4,j):", [t[0] for t in G])

def stats(cs):
    return (sum(x < 0 for x in cs), sum(x == 0 for x in cs),
            sum(x > 0 for x in cs), min((x for x in cs if x > 0), default=None))
def scaled_value(p,q):
    return [sum(G[k][i][j]*p**k*q**(3-k) for k in range(4))
            for i in range(7) for j in range(7)]
for p,q in [(-1,1),(-1,2),(-1,3),(-1,4),(-1,8),(-1,12),(-1,16),(-1,24),
            (-1,32),(-1,64),(0,1)]:
    cs = scaled_value(p,q)
    print("t, constant, Newton coefficient range:", (p,q), cs[0], (min(cs),max(cs)))

# Also test the discriminant on the whole real quadrant, in the ordinary
# monomial basis u=m-4, v=n-4. Clear one common denominator from the cubic.
u,v = sp.symbols("u v")
P = lambda e: sp.Poly(e,u,v,domain=sp.ZZ)
def basis(z):
    return [P((factorial(6)//factorial(i))*prod(z-k for k in range(i))) for i in range(7)]
U,V = basis(u),basis(v)
uv = [[a*b for b in V] for a in U]
A = [sum((uv[i][j].mul_ground(t[i][j]) for i in range(7) for j in range(7)
          if t[i][j]),P(0)) for t in G]
content = reduce(gcd,(int(a.content()) for a in A))
a,b,c1,d = [f.exquo_ground(content) for f in A]
disc = b*b*c1*c1 - 4*a*c1**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c1*d
for name,f in zip(("g0","g1","g2","g3","disc"),(a,b,c1,d,disc)):
    print(name, "bidegree", f.degree_list(), "constant", f.TC(),
          "nonzero-coeff stats (neg,zero,pos,minpos)", stats(f.coeffs()))
print("cubic scale:", sp.Rational(factorial(6)**2,content))
```
