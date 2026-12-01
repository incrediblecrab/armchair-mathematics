```python
import sympy as s
from itertools import combinations
from functools import lru_cache as memo
def binom(n,j):
    return s.prod(n-i for i in range(j))/s.factorial(j)
n,m,a,b,t=s.symbols('n m a b t')
def flag(r):
    # Split into contribution below rank r-1 and contribution per hyperplane of size m.
    @memo(None)
    def f(U):
        if not U:return (1,0)
        if U[-1]==r-1:return (0, f(U[:-1])[0].subs(n,m) if U[:-1] else 1)
        return (binom(n,U[-1])*s.prod(s.binomial(i,j) for i,j in zip(U[:0:-1],U[-2::-1])),0)
    z=[0,0]
    for k in range(r//2+1):
        for S in combinations(range(1,r-1),k):
            if any(j==i+1 for i,j in zip(S,S[1:])):continue
            T=[i for i in range(1,r) if i not in S]
            for u in range(len(T)+1):
                for U in combinations(T,u):
                    for j,v in enumerate(f(U)):z[j]+=v*(-1)**(len(T)-u)*t**k
    return tuple(s.factor(i) for i in z)
for r in (5,6):
    A,B=flag(r)
    print(r,'A=',A,'B=',B)
    for x in [-1,s.Rational(-1,2),s.Rational(-1,4),s.Rational(-1,8)]:
        # apportion lower-rank contribution proportional to C(m,r-1)
        # sign certificate after substitution m=a+r-1, n=m+b+1
        D=s.cancel(A*binom(m,r-1)+B*binom(n,r-1))
        p=s.Poly(D.subs({t:x,n:a+b+r,m:a+r-1}),a,b)
        print(x,'all negative?',all(c<=0 for c in p.coeffs()),'positive terms',[(v,c) for v,c in p.terms() if c>0][:5])
```

