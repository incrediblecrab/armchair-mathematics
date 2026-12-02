```python
from functools import cache
from math import comb
import sympy as sp

def lattice(q, m):
    @cache
    def gb(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return gb(n-1, k-1) + q**k * gb(n-1, k)

    # (rank, old dimension, intersection dimension, unforced label count)
    T = sorted((a+j, a, h, j)
               for a in range(7)
               for h in range(max(0, a-3), min(3, a)+1)
               for j in ([0] if h == 3 else range(min(m, 2-h)+1)))
    Z = [[0]*len(T) for _ in T]
    for u, (r, a, h, j) in enumerate(T):
        for v, (s, b, k, l) in enumerate(T):
            d = b-a-k+h
            if k < h or not 0 <= d <= 3-a+h:
                continue
            if k < 3 and l < j:
                continue
            labels = 1 if k == 3 else comb(m-j, l-j)
            Z[u][v] = labels*q**((3-k)*d)*gb(3-h, k-h)*gb(3-a+h, d)
            assert not Z[u][v] or u == v or r < s
    return [t[0] for t in T], Z

def gamma(q, m):
    ranks, Z = lattice(q, m)
    chains = [{0: 1}]
    f = [1]
    for mask in range(1, 32):
        r = mask.bit_length()
        prev = chains[mask ^ (1 << (r-1))]
        row = {v: sum(n*Z[u][v] for u, n in prev.items())
               for v, s in enumerate(ranks) if s == r}
        chains.append(row)
        f.append(sum(row.values()))
    beta = f.copy()
    for i in range(5):
        for mask in range(32):
            if mask & (1 << i):
                beta[mask] -= beta[mask ^ (1 << i)]
    return tuple(sum(beta[31 ^ S] for S in range(16)
                     if not (S & (S << 1)) and S.bit_count() == j)
                 for j in range(3))

def check_definitions(q, m, G):
    ranks, z = lattice(q, m)
    Z = sp.Matrix(z)
    U = Z.inv()
    for x in (0, 2, 3):
        # chi^rev = mu^rev * zeta; matrix products aggregate convolution.
        K = sp.Matrix(Z.rows, Z.cols, lambda i,j:
                      U[i,j]*x**(ranks[j]-ranks[i]) if U[i,j] else 0) * Z
        H = [0]*Z.rows
        H[-1] = 1
        for i in reversed(range(Z.rows-1)):
            H[i] = sum((-1)**(ranks[j]-ranks[i])*K[i,j]*H[j]/(x-1)
                       for j in range(i+1, Z.rows))
        assert H[0] == sum(g*x**i*(1+x)**(5-2*i) for i,g in enumerate(G))

Q, M = sp.symbols("q m")
def interpolate_q(vals):
    # Newton forward interpolation at q = 2,...,17.
    p, basis = 0, 1
    for i in range(len(vals)):
        p += vals[0]*basis
        vals = [b-a for a,b in zip(vals, vals[1:])]
        basis = basis*(Q-2-i)/sp.Integer(i+1)
    return sp.Poly(p, Q).as_expr()

# Degree bound 15 in q: each old extension has degree at most
# (b-a)(6-b), and summing this over any old flag gives at most 15.
samples = [[gamma(q,m) for m in range(3)] for q in range(2,18)]
coeff = []
for j in range(3):
    vals = [[row[0][j], row[1][j]-row[0][j],
             row[2][j]-2*row[1][j]+row[0][j]] for row in samples]
    coeff.append([interpolate_q(list(col)) for col in zip(*vals)])
G = [a + M*b + M*(M-1)*c/2 for a,b,c in coeff]
for j,row in enumerate(coeff):
    print("G", j, "in basis 1,m,binom(m,2):", [sp.factor(v) for v in row])
for q,m in [(2,0),(2,3),(7,5),(19,11)]:
    got = gamma(q,m)
    assert got == tuple(g.subs({Q:q,M:m}) for g in G)
    check_definitions(q,m,got)
print("q=2, m=0,1,2:", samples[0])

D = sp.Poly(4*(G[1]**2-4*G[0]*G[2]), M, Q)
def shift_certificate(m0):
    rows = []
    for i in range(5):
        f = sp.Poly(D.as_expr(), M).shift(m0).nth(i)
        p = sp.Poly(f,Q).shift(2)
        rows.append((p.degree(), min(p.all_coeffs()), p.nth(0)))
    print("4*disc at q=2+u,m=%d+v:" % m0,
          "(degree in u, minimum coefficient, constant) by v-degree",rows)
    return all(low >= 0 for _,low,_ in rows) and rows[0][2] > 0

if not shift_certificate(0):
    tail = shift_certificate(1)
    base = sp.Poly(D.as_expr().subs(M,0),Q).shift(2)
    if not (tail and min(base.all_coeffs()) >= 0 and base.nth(0) > 0):
        for q in range(2,513):
            if len(sp.factorint(q)) != 1:
                continue
            p = sp.Poly(D.as_expr().subs(Q,q),M)
            boxes = p.intervals(eps=sp.Rational(1,8), inf=0)
            candidates = {0}
            for ((a,b), mult) in boxes:
                candidates.update(range(max(0,int(a)-1),int(b)+3))
            bad = [m for m in sorted(candidates) if p.eval(m)<0]
            if q <= 9 or bad:
                print("q",q,"nonnegative root isolators",boxes,"negative integer samples",bad)
            if bad:
                m = bad[0]
                g = gamma(q,m)
                check_definitions(q,m,g)
                print("WITNESS q,m,G,disc:",q,m,g,g[1]**2-4*g[0]*g[2])
                break
        else:
            print("No negative integer for any prime power q <= 512, all m >= 0.")
```
