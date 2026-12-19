```python
from math import comb
import sympy as S

a, x = S.symbols("a x", integer=True)
# Scale each adverse correction by 6*binom(2*a,a).
# For row length a-g, the ratio of binomial denominators is R(g).
def R(g):
    return S.cancel(S.prod((2*a-i)/(a-i) for i in range(g)))

B = S.factor((a-3)*(a-2)*R(1))
C = {g: S.factor((a-3)*(a-g+1)*(4-g)*R(g)) for g in (2, 3)}
E = {g: S.factor((a-g+1)*(a-g+2)*(6-g)*R(g)) for g in (3, 4, 5)}
print("Scaled adverse weights, before multiplying by T,s,1:", B, C, E)
assert C[2] == C[3]
assert S.expand(E[4]-E[3]-C[2]) == 0 and E[4] == E[5]

# T counts pairs n<=j<=d, m<=i<=c with j<i, so T<=binom(a-2,2).
# s<=d. If d<a-3, at least one unit of C[2] is lost, canceling
# even the largest possible gain E[4]-E[3]. Equality is attainable
# simultaneously at (a,a-1,a-2,a-3)/(2,1).
P = S.expand((a-2)*(a-3)*B/2 + (a-3)*C[2] + E[3])
print("Sharp maximum loss = P(a)/(6*binom(2*a,a)), P(a) =", P)
decrease = S.Poly((2*(2*a+1)*P-(a+1)*P.subs(a,a+1)).subs(a,x+4), x)
print("Certificate for strict decrease, x=a-4:", decrease.as_expr())
assert all(c > 0 for c in decrease.all_coeffs())
print("Global maximum loss:", P.subs(a,4)/(6*comb(8,4)))
print("Global minimum H/K:", 1-P.subs(a,4)/(6*comb(8,4)))

from itertools import combinations
def count_shapes(A):
    return sum(min(c,m-1) for d,c,b,a in combinations(range(1,A+1),4)
               for m in range(2,b+1))
print("Exhaustive shape counts, a<=15 and a<=28:", count_shapes(15), count_shapes(28))
```
