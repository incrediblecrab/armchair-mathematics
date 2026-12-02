```python
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, lcm, prod
import sympy as sp

def stats(a, b):
    lam = (a, b, b-1, b-2)
    n = sum(lam)-1
    D = lcm(*range(1, n+1))
    pairs = list(combinations(range(4), 2))
    triples = [tuple(i for i in range(4) if i != r) for r in range(4)]
    pf = [[0]*4 for _ in lam]
    pre, E, ans = [0]*4, [0]*4, [0]*4
    f1 = s1 = 0
    def row(t, i):
        return tuple(comb(t+lam[i]+i-4, lam[i]-k) for k in (2,1,0))
    cur = [row(1,i) for i in range(4)]
    for t in range(1, n+1):
        A,B,C = zip(*cur)
        cur = [row(t+1,i) for i in range(4)]
        w = (-1)**(t-1)*comb(n,t)*(D//t)
        for i,j in pairs:
            pf[i][j] += B[i]*C[j]-C[i]*B[j]
        for r,(i,j,k) in enumerate(triples):
            pre[r] += A[i]*pf[j][k]-A[j]*pf[i][k]+A[k]*pf[i][j]
            E[r] += pre[r]
            ans[r] += w*E[r]
        f1 += sum((-1)**i * cur[i][0]*E[i] for i in range(4))
        s1 += w*f1
    return tuple(Q(v,D) for v in (-ans[1],ans[2],ans[3],s1))

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [y-x for x,y in zip(values, values[1:])]
    return out

a = sp.Symbol("a")
def poly(x):
    return sp.Poly(x, a, domain=sp.QQ)

for b in range(9, 21):
    d = 4*b-3
    err, endpoints = [], [[], []]
    for L in range(d+2):
        x = b+1+L
        U,V,W,H1 = stats(x,b)
        assert W == Q((x-b-2)*factorial(x-2)*factorial(b),factorial(x+b))
        assert V == (b-1)*W and H1 == U+comb(b,2)*W
        K = Q(6,prod(range(x-3,x+1)))
        clear = prod(range(L+1,L+d+1))
        err.append((H1-K)*clear)
        endpoints[0].append(H1*clear)
        endpoints[1].append(U*clear)

    endpoint_signs = []
    for vals in endpoints:
        c = differences(vals)
        assert not any(c[d:])
        endpoint_signs.append((sum(x>0 for x in c),sum(x<0 for x in c)))
    ds = differences(err)
    assert not any(ds[d:])
    p = poly(0)
    for i in reversed(range(d)):
        p = p*poly(a-(b+1+i)).mul_ground(sp.Rational(1,i+1))+poly(ds[i])
    poles = []
    for i in range(1,d+1):
        q,r = divmod(p,poly(a-b-1+i))
        if r.is_zero:
            p = q
        else:
            poles.append(b+1-i)
    content, primitive = p.primitive()
    print("b =",b,"Newton (+,-) for H1,U:",endpoint_signs,
          "| H1-K: poles",poles,"content/b! =",content/factorial(b),
          "primitive numerator =",sp.factor(primitive.as_expr()),flush=True)
```
