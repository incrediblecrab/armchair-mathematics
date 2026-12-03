```python
from math import comb, factorial, prod, gcd
from fractions import Fraction
import sympy as sp

U = [(i, j) for i in (1, 2, 3) for j in range(3-i, 6-i)]
B = [(i, j) for i, (lam, mu) in enumerate(zip((6,4,3,1), (3,1,0,0)), 1)
     for j in range(i+mu, i+lam)]
assert len(U) == 9 and len(B) == 10

def ideals(cells):
    cells = sorted(cells)
    masks = [0]
    for k, (i, j) in enumerate(cells):
        pred = sum(1 << h for h, (r, s) in enumerate(cells)
                   if (r == i and s < j) or (s == j and r < i))
        masks += [m | (1 << k) for m in masks if m & pred == pred]
    return masks

def contact_counts(cells, contact, limit):
    masks = ideals(cells)
    bit = 1 << sorted(cells).index(contact)
    lo = [[i for i, u in enumerate(masks) if u & v == u] for v in masks]
    hi = [[j for j, v in enumerate(masks) if u & v == u] for u in masks]
    f = [[int(u == 0) for u in masks]]
    g = [[int(v == masks[-1]) for v in masks]]
    for _ in range(limit):
        f.append([sum(f[-1][i] for i in row) for row in lo])
        g.append([sum(g[-1][j] for j in row) for row in hi])
    # At transition a+1 the contact first belongs to the threshold ideal.
    cross = [(i,j) for i,u in enumerate(masks) if not u & bit
             for j in hi[i] if masks[j] & bit]
    counts = {t: [sum(f[a][i]*g[t-1-a][j] for i,j in cross) for a in range(t)]
              for t in range(1, limit+1)}
    assert all(sum(counts[t]) == f[t][-1] for t in counts)
    return counts

A = contact_counts(U, (3,0), 21)
Bcnt = contact_counts(B, (1,6), 21)
H = {t: [sum(A[t][a]*Bcnt[t][a+d] for a in range(t-d)) for d in range(t)]
     for t in A}
def P(L,t):
    return sum(h*comb(L+d,d) for d,h in enumerate(H[t]))

def full_counts(L, limit):
    c = L+9
    cells = sorted([(i,j+c) for i,j in U] + [(i,c) for i in range(4,L+4)]
                   + [(i+L+3,j+L+3) for i,j in B])
    rows = [[j for r,j in cells if r == i] for i in range(1,L+8)]
    lam = [max(row)-i+1 for i,row in enumerate(rows,1)]
    mu = [min(row)-i for i,row in enumerate(rows,1)]
    assert all(l > r for l,r in zip(lam,lam[1:]))
    assert all(l > r or l == r == 0 for l,r in zip(mu,mu[1:]))
    assert cells == [(i,j) for i,(l,m) in enumerate(zip(lam,mu),1)
                     for j in range(i+m,i+l)]
    masks = ideals(cells)
    idx = {m:i for i,m in enumerate(masks)}
    edges = [[(idx[m^b],i) for i,m in enumerate(masks) if m & b and m^b in idx]
             for b in (1 << k for k in range(len(cells)))]
    v = [1] + [0]*(len(masks)-1)
    for t in range(1,limit+1):
        for row in edges:
            for i,j in row:
                v[j] += v[i]
        assert v[-1] == P(L,t), (L,t,v[-1],P(L,t))
    print("full diagram check", L, "lambda", lam, "mu", mu, "P(2)", P(L,2))

for L in (1,4):
    full_counts(L, 21)

# Univariate coefficient lists, lowest degree first. x=L-1.
def mul_linear(p, b):
    q = [0]*(len(p)+1)
    for k,v in enumerate(p):
        q[k] += b*v
        q[k+1] += v
    return q

def evaluate(p, x):
    s = 0
    for v in reversed(p):
        s = x*s+v
    return s

# R[t-degree][x-degree] represents 17! D(L) Q_L(t).
R = [[0]*18 for _ in range(18)]
for j in range(1,19):
    qj = [0]*j
    rising = [1]
    for d,h in enumerate(H[j]):
        scale = h*(factorial(j-1)//factorial(d))
        for k,v in enumerate(rising):
            qj[k] += scale*v
        rising = mul_linear(rising,d+2)
    for r in range(j+2,20):
        qj = mul_linear(qj,r+1)
    assert len(qj) == 18
    lag = [(-1)**(18-j)*comb(17,j-1)]
    for i in range(1,19):
        if i != j:
            lag = mul_linear(lag,-i)
    for i,v in enumerate(lag):
        for k,w in enumerate(qj):
            R[i][k] += v*w

def D(L):
    return prod(L+r for r in range(3,20))

for L in (1,2,4,19,100):
    rt = [evaluate(row,L-1) for row in R]
    for t in (1,2,6,18,19,21):
        assert evaluate(rt,t)*comb(t+L+1,L+2) == factorial(17)*D(L)*P(L,t)

assert all(v % factorial(17) == 0 for v in R[0])
N = [v//factorial(17) for v in R[0]]
x = sp.symbols("x")
nx = sp.Poly(sum(v*x**k for k,v in enumerate(N)),x)
print("N(L) factored, x=L-1:", sp.factor(nx.as_expr()))
print("isolated real roots in x:", nx.intervals(eps=sp.Rational(1,100)))
for L in (1,2,4,10,100):
    print("linear", L, Fraction(evaluate(N,L-1),(L+2)*D(L)))
print("linear asymptotic: power, constant", nx.degree()-18, nx.LC())

def forward(p):
    v = [evaluate(p,k) for k in range(len(p))]
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

print("Newton coefficients for N(L), basis binom(L-1,k):", forward(N))
for name,rows in (("monomials",R),("Newton in L-1",list(map(forward,R)))):
    print(name, "negative, zero, positive:", tuple(
        sum((v > 0)-(v < 0) == s for row in rows for v in row) for s in (-1,0,1)))
    print("negative indices:", [(i,k) for i,row in enumerate(rows)
                                for k,v in enumerate(row) if v < 0][:24])
    print("nonzero degree ranges by t-degree:",
          [(min(ks),max(ks)) if ks else None for row in rows
           for ks in [[k for k,v in enumerate(row) if v]]])
```
