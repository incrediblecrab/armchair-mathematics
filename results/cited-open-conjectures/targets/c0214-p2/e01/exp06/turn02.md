```python
from math import comb
from fractions import Fraction as Q
import sympy as s

# Candidate closed form for EVERY b,c,r, not extrapolated in r.
# A=1/(u*binom(u+v-1,u)) is the beta integral B(u,v).
def beta(u, v):
    return Q(1, u * comb(u + v - 1, u))

def delta(b, c, r):
    a = b + r - 2
    return (beta(a, 4)
            + Q(a-c-3, a+c+3) * beta(a, c+3)
            + Q((c+1)*(a-b-1), a+b+3) * beta(a+1, b+2))

# Independent count directly on the skew shape. Ideals are row-prefix lengths;
# a full second row forces at least the first top-row cell in the shared column.
def skew_counts(b, c, r):
    states = [(u,a,v,w) for u in range(r+1) for a in range(b+2)
              if u or a<b+1 for v in range(b+1) if not v or a>v
              for w in range(c+1) if not w or v>w]
    idx = {I:i for i,I in enumerate(states)}
    edges = []
    for h in range(4):
        es = []
        for i,I in enumerate(states):
            J = I[:h] + (I[h]-1,) + I[h+1:]
            if J in idx:
                es.append((idx[J],i))
        edges.append(es)
    v = [1] + [0]*(len(states)-1)
    n = r+2*b+1+c
    vals = [0]
    for _ in range(n):
        for es in edges:
            for i,j in es:
                v[j] += v[i]
        vals.append(v[-1])
    return vals

# Straight shape (L,b,c): sum of three-path determinants, expanded by the
# odd-order minor-summation identity. y indexes the reversed diagonal entries.
def path_count(L, b, c, t):
    singleton = [0]*3
    pair = [0]*3
    for y in range(t+2):
        f = [comb(y+L-3,L-1), comb(y+b-2,b-1), comb(y+c-1,c-1)]
        for h,(i,j) in enumerate(((0,1),(0,2),(1,2))):
            pair[h] += f[i]*singleton[j] - f[j]*singleton[i]
        singleton = [v+w for v,w in zip(singleton,f)]
    return pair[0]*singleton[2] - pair[1]*singleton[1] + pair[2]*singleton[0]

nshapes = ncounts = 0
for b in range(3,12):
    for c in range(1,b-1):
        for r in (2,3,5,9):
            V = skew_counts(b,c,r)
            n = len(V)-1
            direct = sum(Q((-1)**(t-1)*comb(n,t)*V[t],t) for t in range(1,n+1))
            assert direct == delta(b,c,r) > 0, (b,c,r,direct,delta(b,c,r))
            for t,Vt in enumerate(V[1:],1):
                expected = (comb(t+r-1,r)*path_count(b+1,b,c,t)
                            - path_count(b+1+r,b,c,t) + path_count(b+r,b,c,t))
                assert Vt == expected, (b,c,r,t,Vt,expected)
                ncounts += 1
            nshapes += 1
print("Direct skew-shape certificates:", nshapes, "linear coefficients and",
      ncounts, "integer-alphabet counts agree exactly.")

# Verify the symbolic clearing step with U=(1-x)^b, V=(1-x)^(c+1).
# The two truncated binomial transforms below come from the pairs (1,2),(1,3).
x,U,V,C = s.symbols("x U V C")
Sb = (1-U)/x
Sc = (V-1+(C+1)*x)/x**2
W = 1+(1-2*x)*((C+1)*Sb-Sc)
assert s.cancel(x*x*W-((1-x)**2-(1-2*x)*(V+(C+1)*x*U))) == 0
print("Symbolic density identity verified:")
print("H = x^(b-2)*(1-x)^2 * [1-(1-2*x)*((1-x)^(c-1)+(c+1)*x*(1-x)^(b-2))].")
print("Delta = integral x^(r-1)*(1-x)*H dx on [0,1].")
print("For x>=1/2 the bracket is >=1. For 0<x<1/2 its subtracted term is")
print("at most (1-x)^(c+1)*(1+(c+1)*x) < 1, since b-2>=c and 1-2*x<=(1-x)^2.")
for p in ((3,1,2),(8,6,2),(11,4,9),(30,28,2),(30,1,100)):
    print(p, "Delta =", delta(*p))
```
