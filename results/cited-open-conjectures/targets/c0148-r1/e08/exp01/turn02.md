```python
from functools import cache
from itertools import accumulate, product
from math import prod
import sympy as S

q, t = S.symbols("q t")

def parts(n, cap):
    if n == 0:
        yield ()
    for h in range(min(n, cap), 0, -1):
        for p in parts(n-h, h):
            yield (h,) + p

def dom(a, b):
    return len(a) <= len(b) and all(x >= y for x,y in zip(accumulate(a), accumulate(b)))

@cache
def strips(v, h):
    ans = []
    for e in product(*(range(lo, hi+1) for lo,hi in zip(v[1:]+(0,), v))):
        if sum(v)-sum(e) != h:
            continue
        changed = {j for i in range(len(v)) for j in range(e[i],v[i])}
        factors = []
        for i in range(len(v)):
            if e[i] != v[i]:
                for j in range(e[i]):
                    if j not in changed:
                        leg = sum(w > j for w in v[i+1:])
                        factors.append((e[i]-1-j, v[i]-1-j, leg))
        ans.append((tuple(x for x in e if x),tuple(factors)))
    return ans

def b(a,l):
    return (1-q**a*t**(l+1))/(1-q**(a+1)*t**l)

@cache
def mono(v, p):
    if not p:
        return S.Integer(not v)
    return S.cancel(sum(
        prod(b(a,l)/b(A,l) for a,A,l in fs)*mono(e,p[1:])
        for e,fs in strips(v,p[0]) if dom(e,p[1:])))

def qt_order_of_norm(v):
    # 1-q^a t^b has a simple zero along qt=1 exactly when a=b>0.
    return sum(h-1-j == 1+sum(w > j for w in v[i+1:])
               for i,h in enumerate(v) for j in range(h))

# At width four a strip of size four has coefficient 1 and removes
# one cell from every column. Only one residual monomial outside
# the (4,1,1,1) hook is needed for either group of seven Jack zeros.
xi, beta = (4,4,1,1,1), (3,3,3,1,1)
a = mono(xi,beta)
expected = (1+q)*(1+q+q**2)*(1-t)**2/((1-q*t)*(1-q**2*t))
assert S.cancel(a-expected) == 0
print("Exceptional residual monomial of monic P:", S.factor(a))

for r in (3,4):
    mu = (4,)*r + (1,)*3
    L = [p for p in parts(sum(mu),4) if dom(mu,p)]
    exceptional = (4,)*(r-2) + beta
    upper = [p for p in L if p[:r-1] == (4,)*(r-1) or p == exceptional]
    assert upper == L[:8] and upper[0] == mu and upper[-1] == exceptional
    v = mu
    for _ in range(r-2):
        dest = (4,)*(v.count(4)-1)+(1,)*3
        assert strips(v,4) == [(dest,())]
        v = dest
    hook = (4,1,1,1)
    assert v == xi and strips(v,4) == [(hook,())]
    vm, vh = qt_order_of_norm(mu), qt_order_of_norm(hook)
    assert (vm,vh) == (2,1)
    # Hook residuals are integral after multiplying by c_hook, by (2.5).
    # The exceptional residual above has only a simple pole. Hence all
    # eight top monomial coefficients of integral J vanish at t=q^-1;
    # unitriangular Kostka inversion gives the same eight Schur zeros.
    print("r =",r,"ord(c_mu) =",vm,"ord(c_hook) =",vh,
          "identically zero strict Schur targets at m=1:",upper[1:])
```
