```python
import sympy as S
from collections import Counter

q, K, U = S.symbols("q K U")  # K=q^k, U=q^(3h+1)
def br(x):
    return (1-x)/(1-q)

def ratio(num, den):
    return S.prod(br(x) for x in num) / S.prod(br(x) for x in den)

a1 = ratio([K**2/q, K**2*q**2, K**3], [K*q, K*q**3, K**3/q])
a2 = ratio([K/q**2, K, K**2/q, K**3*q**3], [K*q, K**2/q**2, K**2*q**4])
a3 = ratio([K, K**3/q**2, K**5*q], [K**2/q**2, K**3/q, K**4*q**2])
b1 = ratio([q**5, q**9, U*q**11], [q**4, q**8, U*q**13])
b2 = ratio([q**3, q**5, U*q**7], [q**4, q**4, U*q**9])
b3 = ratio([q**3, q**7, U*q**3], [q**4, q**8, U*q**5])
A = S.factor(S.cancel(a1 + q*a2 + (K/q)*(a3-1)))
B = S.factor(S.cancel(b1 + q*b2 + q**2*b3 - 1))
print("A / (base product * q^(base shift-k+1)) =", A)
print("B / (base product * q^(base shift)) =", B)

# Reconstruct the quotient of products of [i] in canonical form by descending
# cyclotomic indices; a negative multiplicity is an actual denominator.
def brackets(expr):
    N, D = S.fraction(S.factor(expr))
    degree = max(S.degree(N,q), S.degree(D,q))
    mult = Counter()
    for pol, sign in ((N,1), (D,-1)):
        pol = S.Poly(pol,q)
        for d in range(2, 2*degree+3):
            cyc = S.Poly(S.cyclotomic_poly(d,q),q)
            while pol.degree() >= cyc.degree():
                quot, rem = pol.div(cyc)
                if rem:
                    break
                pol = quot
                mult[d] += sign
        if pol.as_expr() not in (1,-1,q,-q):
            print("  noncyclotomic remainder:", sign, pol.as_expr())
    m = Counter()
    for i in range(max(mult, default=1),1,-1):
        m[i] = mult[i] - sum(v for a,v in m.items() if a%i == 0)
    return {i:m[i] for i in sorted(m) if m[i]}

for k in (3,4,5,8,11):
    diff = brackets(A.subs(K,q**k))
    print("A k", k, "factor changes to base:", diff)
for h in (1,2,3,5,9):
    diff = brackets((B/q).subs(U,q**(3*h+1)))
    print("B h", h, "factor changes to base:", diff)
```
