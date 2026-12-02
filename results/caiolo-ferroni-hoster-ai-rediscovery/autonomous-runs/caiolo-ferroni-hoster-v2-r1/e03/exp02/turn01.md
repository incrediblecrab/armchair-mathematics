```python
from collections import Counter
from itertools import product
from math import comb
import sympy as S

k, z, q, s, u, x = S.symbols("k z q s u x")

def bc(v, j):
    return S.prod(v-i for i in range(j)) / S.factorial(j)

def w(v):
    return S.Matrix([bc(v-1, 3), 4*bc(v, 3)-2*v+3, bc(v, 2)-1])

# Count subset flags below rank 4; inclusion-exclusion at rank 4
# then gives sum_H w(|H|) - w(n).
def flags(v, mask):
    ans = 1
    for j in (3, 2, 1):
        if mask & (1 << (j-1)):
            ans *= bc(v, j)
            v = j
    return ans

def beta(v, mask):
    return sum((-1)**(mask.bit_count()-i.bit_count()) * flags(v, i)
               for i in range(8) if (mask & i) == i)

wf = S.Matrix([beta(k, 7), sum(beta(k, i) for i in (6, 5, 3)), beta(k, 2)])
assert (wf-w(k)).applyfunc(S.expand) == S.zeros(3, 1)

R = (w(k)/bc(k, 4)).applyfunc(S.factor)
d = (R-R.subs(k, k+1)).applyfunc(S.factor)
tau = S.factor((d[1]-4*d[0])/d[2])
D = R.subs(k, 4)-R
tau4 = S.factor((D[1]-4*D[0])/D[2])
print("d_A, d_C, adjacent slope:", d[0], d[2], tau)
for shift, bound in [(4, S.Rational(9,8)), (5, S.Rational(7,5))]:
    num, den = S.fraction(S.factor((tau-bound).subs(k, z+shift)))
    print("slope minus", bound, "at k=z+"+str(shift), ":", S.expand(num), "/", S.expand(den))
print("full 4-to-n slope minus 7/5:", S.factor(tau4-S.Rational(7,5)))

def moment_vector(Q, L):
    n = Q*L
    h = bc(n, 4)-bc(Q, 4)*L**4
    m0 = Q**4-(Q-L)
    m1, m2, m3 = (bc(Q, j)*L**j*Q**(4-j) for j in (1, 2, 3))
    return S.Matrix([m3-m2+m1-m0, 4*m3-2*m1+3*m0, m2-m0])+h*w(4)-w(n)

# Independently invert the dual characteristic kernel.  Matrix[t,i]
# sums over all lower flats of type i below one fixed flat of type t.
# Thus convolution reverses matrix order and chi^rev = Z * mu^rev.
def kernel_gamma(n, hist):
    sizes = sorted(hist)
    rank = [0, 1, 2, 3]+[4]*len(sizes)+[5]
    cards = [0, 1, 2, 3]+sizes+[n]
    m = len(rank)
    Z = S.eye(m)
    for t in range(1, m):
        for j in range(min(rank[t], 4)):
            Z[t,j] = comb(cards[t], j)
    for j, v in enumerate(sizes, 4):
        Z[m-1,j] = hist[v]
    mu = Z.inv()

    def evaluate(X):
        X = S.Integer(X)
        mr = S.Matrix(m, m, lambda t,i: mu[t,i]*X**(rank[t]-rank[i])
                      if rank[t] >= rank[i] else 0)
        cr = Z*mr
        H = [S.Integer(1)]
        for t in range(1, m):
            H.append(sum((-1)**(rank[t]-rank[i])*cr[t,i]*H[i]
                         for i in range(t))/(X-1))
        return H[-1]

    A, C = evaluate(0), evaluate(-1)
    B = (evaluate(2)-81*A-4*C)/18
    for X in (-3, -2, 3):
        assert evaluate(X) == A*(1+X)**4+B*X*(1+X)**2+C*X**2
    return S.Matrix([A, B, C])

for Q in (5, 7, 11, 13):
    L = 8*Q//9
    n = Q*L
    graphs = Counter()
    for a,b,c,e in product(range(Q), repeat=4):
        v = sum(((((a*i+b)*i+c)*i+e) % Q) < L for i in range(Q))
        if v >= 4:
            graphs[v] += 1
    h = comb(n,4)-sum(count*comb(v,4) for v,count in graphs.items())
    assert h == comb(n,4)-comb(Q,4)*L**4
    hist = graphs.copy()
    hist[4] += h
    G = kernel_gamma(n, hist)
    assert G == sum((count*w(v) for v,count in hist.items()), -w(n))
    if 3*L-2*Q >= 4:
        assert G == moment_vector(Q,L)
    A,B,C = G
    print("q,l,h:", (Q,L,h), "graph sizes:", sorted(graphs.items()),
          "gamma:", tuple(G), "discriminant:", B**2-4*A*C, "ratio:", B**2/(A*C))

# The bounded offset u handles floor(s*q) without assuming a residue class.
P = [S.Poly(v, q) for v in moment_vector(q, s*q+u)]
assert all(p.degree() == 7 for p in P)
a,b,c = [S.factor(p.nth(7)) for p in P]
print("q^7 coefficients:", (a,b,c))
print("limiting ratio minus 112/5:", S.factor(b**2/(a*c)-S.Rational(112,5)))
opt = {s:S.Rational(8,9)}
a,b,c = [v.subs(opt) for v in (a,b,c)]
a1,b1,c1 = [p.nth(6).subs(opt) for p in P]
print("optimal limits B/A, C/A, ratio:", b/a, c/a, b**2/(a*c))
print("first correction lim q*(ratio-112/5):",
      S.factor(b**2/(a*c)*(2*b1/b-a1/a-c1/c)))
```
