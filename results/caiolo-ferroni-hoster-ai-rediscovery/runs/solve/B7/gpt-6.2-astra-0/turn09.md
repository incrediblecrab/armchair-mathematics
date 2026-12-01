```python
# Check the hyperplane decomposition for paving matroids on the Witt design S(4,5,11).
# Every four-set belongs to one of 66 five-point hyperplanes. Rank is 5.
from itertools import permutations, combinations
from math import comb, factorial
from collections import Counter
import sympy as sp
r,n=5,11
blocks={5:66}
p=[Counter() for _ in range(r-1)]
for w in permutations(range(r-1)):
    D=[i for i in range(len(w)-1) if w[i]>w[i+1]]
    if any(b==a+1 for a,b in zip(D,D[1:])): continue
    p[w[0]][len(D)]+=1
weights=[sum(v*comb(h-1-k,r-2-k) for h,v in blocks.items())-comb(n-1-k,r-2-k) for k in range(r-1)]
x=sp.Symbol("x")
g=sum(c*sum(b*x**i for i,b in z.items()) for c,z in zip(weights,p))
h=sp.Poly(sum(b*x**i*(1+x)**(r-1-2*i) for (i,),b in sp.Poly(g,x).terms()),x)
print("Witt matroid: weights",weights,"gamma",g,"H",h.as_expr(), "negative roots",h.count_roots(-sp.oo,0))
# Independent calculation of the flag h-numbers by inclusion-exclusion.
def alpha(S):
    sizes=sorted(S)
    if not sizes:return 1
    if sizes[-1]==r-1:
        sizes.pop(); m=5;v=66
    else:m=n;v=1
    for j in sizes[::-1]:v*=comb(m,j);m=j
    return v
def beta(S):
    return sum((-1)**(len(S)-j)*sum(alpha(T) for T in combinations(S,j)) for j in range(len(S)+1))
G=0
for j in range(r//2+1):
    for S in combinations(range(1,r-1),j):
        if all(b>a+1 for a,b in zip(S,S[1:])): G+=beta(set(range(1,r))-set(S))*x**j
assert sp.expand(G-g)==0
print("General argument: in rank r paving, for T contained in [r-2], beta(T union {r-1}) = sum_H E(|H|,T) - E(n,T). Theorem 4.9 and Proposition 6.10 expand gamma in the common compatible family p_{r-2,k}^{[r-2]}. Its weights are nonnegative: count (r-1)-sets containing a fixed (k+1)-set by their unique spanning hyperplane. This excludes every paving matroid.")
```
