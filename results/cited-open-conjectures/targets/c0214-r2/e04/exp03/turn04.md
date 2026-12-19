```python
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, lcm, prod
import sympy as sp

def stats(a,b):
    lam = (a,b,b-1,b-2)
    n = sum(lam)-1
    D = lcm(*range(1,n+1))
    row = lambda t,i: [comb(t+lam[i]+i-4, lam[i]-k) for k in (2,1,0)]
    pf = [[0]*4 for _ in lam]
    triples = [tuple(i for i in range(4) if i!=r) for r in range(4)]
    pre, E, ans = [0]*4,[0]*4,[0]*4
    f1 = s1 = 0
    cur = [row(1,i) for i in range(4)]
    for t in range(1,n+1):
        A,B,C = zip(*cur)
        cur = [row(t+1,i) for i in range(4)]
        w = (-1)**(t-1)*comb(n,t)*(D//t)
        for i,j in combinations(range(4),2):
            pf[i][j] += B[i]*C[j]-C[i]*B[j]
        for r,(i,j,k) in enumerate(triples):
            pre[r] += A[i]*pf[j][k]-A[j]*pf[i][k]+A[k]*pf[i][j]
            E[r] += pre[r]
            ans[r] += w*E[r]
        f1 += sum((-1)**i * cur[i][0]*E[i] for i in range(4))
        s1 += w*f1
    return tuple(Q(v,D) for v in (-ans[1],ans[2],ans[3],s1))

a = sp.Symbol('a')
for b in range(9,17):
    d = 4*b-3  # cell count of the largest core, m=1
    rows = []
    for L in range(d+2):
        x = b+1+L
        U,V,W,H1 = stats(x,b)
        predicted = Q((x-b-2)*factorial(x-2)*factorial(b),factorial(x+b))
        assert W == predicted and V == (b-1)*W and H1 == U+comb(b,2)*W, (b,L)
        K = Q(6,prod(range(x-3,x+1)))
        rows.append((H1-K)*prod(range(L+1,L+d+1)))
    # Clearing the common denominator gives a polynomial of degree < d.
    # Convert its forward differences in L to the power basis in a.
    diffs = []
    while rows:
        diffs.append(rows[0])
        rows = [y-x for x,y in zip(rows,rows[1:])]
    assert all(v==0 for v in diffs[d:])
    p = sp.Poly(0,a)
    for i in reversed(range(d)):
        p = p*sp.Poly(a-(b+1+i),a).mul_ground(sp.Rational(1,i+1))+sp.Poly(diffs[i],a)
    poles = []
    for i in range(1,d+1):
        div = sp.Poly(a-b-1+i,a)
        q,r = divmod(p,div)
        if r.is_zero:
            p = q
        else:
            poles.append(b+1-i)
    print("b =",b,"H1-K: uncancelled poles =",poles, "numerator =",sp.factor(p.as_expr()),flush=True)
```


