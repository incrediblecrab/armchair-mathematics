```python
from functools import cache
from math import comb, prod
from sympy import Poly, symbols, ZZ

x = symbols("x")
def P(expr):
    return Poly(expr, x, domain=ZZ)

# In the chain expansion of mu, a chain with l gaps has weight (-1)^l.
# In chi^rev = mu^rev * zeta, the final zeta factor takes either zero
# gaps or just the last gap. Combine those terms, sign-twist and divide
# by x-1 to get this off-diagonal coefficient of the reduced kernel.
@cache
def K(word):
    n, h = sum(word), word[-1]
    return P((-1)**(n+len(word)) * sum(x**i for i in range(n-h, n)))

# H* = (delta-K)^(-1): sum over all ways to split a given flag into blocks.
@cache
def H(word):
    if not word:
        return P(1)
    return sum((K(word[:i])*H(word[i:]) for i in range(1,len(word)+1)), P(0))

stable = [S for S in range(32) if not S & (S<<1)]
boolean_gamma = [0]*4
direct = [P(0) for _ in range(3)]
params = [(2,8,1), (2,7,2), (5,7,3)]

@cache
def G(q,n,k):
    if not 0 <= k <= n:
        return 0
    return prod(q**(n-h)-1 for h in range(k)) // prod(q**(k-h)-1 for h in range(k))

for T in range(64):
    I = [i+1 for i in range(6) if T>>i & 1]
    J = [0,*I,7]
    word = tuple(b-a for a,b in zip(J,J[1:]))
    w = [sum((-1)**(6-len(I)-j) for S in stable if S.bit_count()==j and not S&T)
         for j in range(4)]
    assert H(word) == sum((a*P(x**j*(1+x)**(6-2*j)) for j,a in enumerate(w)),P(0))
    num = prod(comb(7-a,b-a) for a,b in zip(J,J[1:]))
    for j in range(4):
        boolean_gamma[j] += w[j]*num
    for family,(q,d,m) in enumerate(params):
        if not I:
            num = 1
        else:
            i = I[0]
            N = (G(q,d,i)-G(q,m,i) if family==0 else
                 m*q**(6-i)*G(q,5,i-1)+q**(2*(7-i))*G(q,5,i-2) if family==1 else
                 G(q,7,i)-m*G(q,6,i)+comb(m,2)*G(q,5,i)-comb(m-1,2)*G(q,4,i))
            num = N*prod(G(q,d-a,b-a) for a,b in zip(I,I[1:]))
        direct[family] += num*H(word)

print("Flag weights agreeing with Definitions 2.4, 2.8 and 3.1: 64/64")
print("Boolean rank-7 gamma:",boolean_gamma)
for name,param,p in zip(("flat","slices","conic"),params,direct):
    print(name,param,"H* coefficients in ascending order:",list(reversed(p.all_coeffs())))
```
