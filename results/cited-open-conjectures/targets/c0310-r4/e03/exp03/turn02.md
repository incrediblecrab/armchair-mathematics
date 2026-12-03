```python
from math import comb, factorial, prod
from fractions import Fraction

# Same dominant-column family as turn 1. Certify the sign at every degree
# without expanding the degree-8020 last-column entry at the largest rank.
R = 20
samples = [[[] for i in range(s+1)] for s in range(R)]

def sample(x):
    f = [prod(h + (n+1-h)*x for h in range(1, n+1)) for n in range(2*R-2)]
    A = [[f[i+j] for j in range(R-1)] for i in range(R)]
    B = [[int(i == j) for j in range(R)] for i in range(R)]
    den = 1
    for s in range(R-1):
        p = A[s][s]
        assert p > 0
        for i in range(s+1, R):
            v = A[i][s]
            for j in range(s+1, R-1):
                A[i][j] = (p*A[i][j] - v*A[s][j]) // den
            for j in range(s+1):
                B[i][j] = (p*B[i][j] - v*B[s][j]) // den
            B[i][i] = p
        den = p
    for s in range(1, R):
        for i in range(s+1):
            if x <= s*s-i:
                samples[s][i].append(B[s][i])

def interpolate(v):
    # Newton forward differences, then convert to ordinary monomials.
    a = []
    fac = 1
    for j in range(len(v)):
        c, rem = divmod(v[0], fac)
        assert rem == 0
        a.append(c)
        v = [y-x for x,y in zip(v, v[1:])]
        fac *= j+1
    p = [a[-1]]
    for j in range(len(a)-2, -1, -1):
        p = ([a[j]-j*p[0]] +
             [p[h-1]-j*p[h] for h in range(1, len(p))] + [p[-1]])
    return p

for x in range((R-1)**2+1):
    sample(x)

# q_i is the signed cofactor; D = sum_i q_i f_{M-s+i}, s=r-1.
# f_n >= (n+t) f_{n-1} coefficientwise by pairing the first n-1 factors.
# Reversing coefficients also gives f_n >= (1+nt) f_{n-1}; hence
# f_M >= W_l (1+t)^l f_{M-l}, W_l = (M+1) falling l / 2^l.
# Bound the negative part of q_{s-l} by b_l (1+t)^l q_s.
# This gives the coefficientwise lower bound D >= (1-T) q_s f_M,
# where T = sum_{l>=1} b_l/W_l.
covered = 0
worst = (Fraction(0), 0)
for r in range(2, R+1):
    s = r-1
    M = r**3 + 2*s
    S = r**3 + r*s
    q = [interpolate(v) for v in samples[s]]
    delta = prod(factorial(i)**2 for i in range(s))
    for i, p in enumerate(q):
        assert p == p[::-1]
        assert p[0] == (-1)**(s-i)*delta*comb(s,i)*factorial(s)//factorial(i)
    g = q[s]
    assert all(c > 0 for c in g) and len(g)+M-1 == S
    T, W = Fraction(0), Fraction(1)
    bs = []
    for l in range(1, s+1):
        g = [g[0]] + [x+y for x,y in zip(g,g[1:])] + [g[-1]]
        p = q[s-l]
        assert len(p) == len(g)
        b = max(0, max((-x+y-1)//y for x,y in zip(p,g)))
        assert all(x + b*y >= 0 for x,y in zip(p,g))
        W *= Fraction(M-l+2, 2)
        T += b/W
        bs.append(b)
    if T < 1:
        covered += S+1
    worst = max(worst, (T,r))
    print("r", r, "degree", S, "all coefficients strictly positive" if T < 1 else "bound inconclusive",
          "exact floor(1000*T)", (1000*T)//1, flush=True)
    if r in (3,R):
        print("  b_l =", bs, "T =", T)
print("Total ordinary coefficients certified:", covered)
print("Worst T and its rank:", str(worst[0]), worst[1])
```
