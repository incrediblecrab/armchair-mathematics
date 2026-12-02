```python
from itertools import combinations
import sympy as S

q, Q, n, l, i, x = S.symbols("q Q n l i x")
base = {(): 1, (1,): n, (2,): l, (1, 2): i}

def subsets(ranks):
    return [J for k in range(len(ranks) + 1) for J in combinations(ranks, k)]

def cone_flags(f, k, P):
    out = {}
    for J in subsets(range(1, k + 1)):
        chain = J + (k + 1,)
        count = 0
        for p in range(len(chain)):  # first selected flat containing the apex
            proj = chain[:p] + tuple(j - 1 for j in chain[p:])
            T = tuple(sorted(set(proj) - {0, k}))
            # Choose the graph on the largest apex-avoiding flat once.
            count += P**(chain[p - 1] if p else 0) * f[T]
        out[J] = S.expand(count)
    return out

f = cone_flags(cone_flags(base, 3, q), 4, Q)

# Definitions 2.4, 2.8, 3.1 give K H* = Z, where for rank gap d,
# Z=(-x)^d and K=(-1)^d(1+...+x^d). Expand K^{-1}Z by chains.
def bracket(d):
    return sum(x**j for j in range(d))

H = 0
for J, count in f.items():
    ranks = (0,) + J + (5,)
    gaps = [b-a for a, b in zip(ranks, ranks[1:])]
    weight = (-1)**(5+len(J)+1) * bracket(gaps[-1])
    weight *= S.prod(bracket(d+1) for d in gaps[:-1])
    H += count * weight
H = S.Poly(H, x)
A = H.nth(0)
B = S.expand(H.nth(1) - 4*A)
C = S.expand(H.nth(2) - 6*A - 2*B)
assert H == S.Poly(A*(1+x)**4 + B*x*(1+x)**2 + C*x**2, x)

a = i-n-l+1
u, v, w = (l-1)/a, (n-1)/a, 1/a
t, s = 1/q, 1/Q
D = t+s**2
b = u+v+D*(1+v)+(t**2+s**2*t**2+s**3)*(1+u)+t**3+s**3*t**3+s**4
c = D*(u+w)+(t**3+s**4)*v+s**2*t**2*D*(1+u)
rem = (v-w) + (t**2*(1-t)+2*t*s**2)*v/D + (t**2+s**3)*(1+u) + t**3+s**3*t**3+s**4
checks = [A-q**3*Q**4*a, B-A*b, C-A*c, b-D-c/D-rem]
print("Symbolic residuals (A, B, C, separator):", [S.cancel(z) for z in checks])

def conic_base(p):
    pts = ([(1,j,k) for j in range(p) for k in range(p)]
           + [(0,1,k) for k in range(p)] + [(0,0,1)])
    squares = {j*j % p for j in range(p)}
    X = [(a,b,c) for a,b,c in pts if (b*b-a*c) % p not in squares]
    sizes = [sum((a*r+b*s+c*t) % p == 0 for a,b,c in X) for r,s,t in pts]
    return len(X), sum(m >= 2 for m in sizes), sum(m for m in sizes if m >= 2)

for p in (5, 7, 11, 13, 17, 19, 31):
    N, L, I = conic_base(p)
    assert (N,L,I) == (p*(p-1)//2, p*p, (p+1)*N)
    sub = {q:p, Q:p*p, n:N, l:L, i:I}
    aa, bb, cc = (z.subs(sub) for z in (A,B,C))
    sep = -1/D.subs(sub)
    R = bb**2/(4*aa*cc)
    assert aa+bb*sep+cc*sep**2 < 0
    if p == 5:
        hp = S.Poly(H.as_expr().subs(sub), x)
        print("q=5 base, final point count:", (N,L,I), f[(1,)].subs(sub))
        print("gamma:", (aa,bb,cc), "H*:", hp.as_expr())
        print("separator, G(separator), discriminant:", sep, aa+bb*sep+cc*sep**2, bb**2-4*aa*cc)
        print("squarefree degree and exact negative-root count:", hp.sqf_part().degree(), hp.count_roots(-S.oo,0))
    print("q, exact R:", p, R)

N = q*(q-1)/2
sub = {Q:q**2, n:N, l:q**2, i:(q+1)*N}
abc = [S.Poly(z.subs(sub, simultaneous=True), q) for z in (A,B,C)]
print("Conic h=2 leading (degree, coefficient):", [(z.degree(),z.LC()) for z in abc])
R = S.cancel(abc[1].as_expr()**2 / (4*abc[0].as_expr()*abc[2].as_expr()))
print("Conic h=2 limits of R and q(R-2):", S.limit(R,q,S.oo), S.limit(q*(R-2),q,S.oo))
```
