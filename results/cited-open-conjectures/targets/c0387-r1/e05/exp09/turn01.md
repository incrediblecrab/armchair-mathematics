```python
from math import comb
from itertools import product
from sympy import Poly, symbols, oo

def triples(n):
    return ((i, j, n-i-j) for i in range(n+1) for j in range(n-i+1))

def cut(a):
    a1,a2,a3,a4,a5,a6 = a
    x = a1+a3
    before13 = (comb(x+1,3) + (a2+a4+2)*comb(x+1,2)
                + (x+1)*(a2+1)*(a4+1))
    return before13*(a5+a6+1)*comb(a1+a2+a4+2,2)

def direct(u,v):
    return sum(cut((a,b,c,d,e,f))
               for a,c,e in triples(u) for b,d,f in triples(v))

# cut is a polynomial of total degree 6 in the six lane occupancies.
# Summing prod binom(a_i,b_i) over a triple with total u gives
# binom(u+2,sum(b_i)+2), so triangular interpolation is exact globally.
C = {}
for n in range(7):
    for p in range(n+1):
        q = n-p
        c = direct(p,q)-sum(w*comb(p+2,i+2)*comb(q+2,j+2)
                             for (i,j),w in C.items())
        if c:
            C[p,q] = c
print("conditional binomial coefficients (p,q):weight", C)

ms = [*range(1,37),48,64,96]
K = 4*max(ms)+8
B = [[comb(u+2,i+2) for i in range(7)] for u in range(K+1)]
A = [[sum(c*B[u][i]*B[v][j] for (i,j),c in C.items())
      for v in range(K-u+1)] for u in range(K+1)]
for u,v in [(3,6),(8,2),(4,5)]:
    assert A[u][v] == direct(u,v)

t = symbols('t')
tested = zeros = negatives = 0
for m in ms:
    s = 4*m+2
    D = s+6             # denominator exponent; common index 6
    W = [comb(n+2,2)**(m-1) for n in range(D+1)]
    L = [sum(A[u][k-u]*W[u]*W[k-u] for u in range(k+1))
         for k in range(D+1)]
    diff = [(-1)**j*comb(D,j) for j in range(D+1)]
    h = [sum(diff[j]*L[k-j] for j in range(k+1)) for k in range(D+1)]
    assert h[s+1:] == [0]*(D-s) and h[:s+1] == h[:s+1][::-1]
    g = []
    for i in range(s//2+1):
        g.append(h[i]-sum(c*comb(s-2*j,i-j) for j,c in enumerate(g)))
    if m == 1:
        assert g == [1,14,18,0]
    else:
        tested += len(g)-1
        zeros += g[1:].count(0)
        negatives += sum(x<0 for x in g)
    if m <= 3 or min(g)<0:
        print("m",m,"L through middle",L[:s//2+1],"h*",h[:s+1],"gamma",g)
    if 2 <= m <= 6:
        G = Poly.from_list(g[::-1],t)
        print("m",m,"distinct negative gamma roots",G.count_roots(-oo,0),
              "degree",G.degree(),"last coefficient",g[-1])
print("gate m tested beyond control",ms[1:],"nonconstant entries",tested,
      "zeros",zeros,"negative",negatives)
```
