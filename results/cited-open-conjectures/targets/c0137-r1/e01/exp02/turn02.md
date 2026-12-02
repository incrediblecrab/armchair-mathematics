```python
import math
import signal
import time
from itertools import chain
import sympy as s
from sympy.external.gmpy import GROUND_TYPES

x = s.symbols("x")
def P(f):
    return s.Poly(f, x, domain=s.ZZ)

# For p > 25 the cyclotomic remainders are periodic in p modulo 2d.
# At a zero, 2xN' has remainder A+pB; check multiplicities as well.
orders = {}
for d in range(1, 26):
    c = P(s.cyclotomic_poly(d, x))
    for j in range(1, 2*d, 2):
        if math.gcd(j, d) != 1:
            continue
        u, v = x**(j % d), x**(((j+1)//2) % d)
        if not P((1+x)*(1+u)-v).rem(c).is_zero:
            continue
        orders.setdefault(d, []).append(j)
        A = P(2*x*(1+u)-v).rem(c)
        B = P(2*(1+x)*u-v).rem(c)
        if B.is_zero:
            assert not A.is_zero
        else:
            i = B.degree()
            h = -s.Rational(A.nth(i), B.nth(i))
            assert (not h.is_Integer or h <= 25 or h % (2*d) != j
                    or not (A+h*B).is_zero or not s.isprime(h))
print("Cyclotomic orders -> p residues modulo twice the order:", orders, flush=True)
assert orders == {3: [1, 5], 12: [5, 19]}

def trace(p):
    k = (p+1)//2
    coeff = [0]*(k+1)
    coeff[0] = -1
    for j in (k, k-1):
        for i in range(j//2+1):
            coeff[j-2*i] += (-1)**i * (j*math.comb(j-i, i)//(j-i))
    T = s.Poly.from_list(coeff[::-1], x, domain=s.ZZ).exquo(P(x+1))
    if p % 24 in (5, 19):
        T = T.exquo(P(x*x-3))
    return T

def power_obstruction(p, r):
    k = (p+1)//2
    extra = p % 24 in (5, 19)
    tested = 0
    for q in range(r+1, 300*r+3000, r):
        if not s.isprime(q):
            continue
        tested += 1
        for t in range(2, q):
            u, v = pow(t,p,q), pow(t,k,q)
            if ((1+t)*(1+u)-v) % q:
                continue
            if (t*t+t+1) % q == 0 or (extra and (t**4-t*t+1) % q == 0):
                continue
            deriv = (t*(1+u)+p*(1+t)*u-k*v) % q
            z = pow(t,(q-1)//r,q)
            if deriv and z != 1:
                return q, t, deriv, z
        if tested >= 35:
            break

class Budget(Exception):
    pass
def timeout(sig, frame):
    raise Budget
signal.signal(signal.SIGALRM, timeout)

start = time.monotonic()
done, pending = [], []
print("SymPy ground types:", GROUND_TYPES, flush=True)
for p in s.primerange(103, 1000):
    if time.monotonic()-start > 240:
        break
    T = trace(p)
    try:
        signal.alarm(6)
        unit, fs = T.factor_list()
    except Budget:
        pending.append((p, "trace"))
        continue
    finally:
        signal.alarm(0)
    assert unit == 1
    if sum(e for f,e in fs) != 1:
        f = fs[0][0]
        F, G = [h.transform(P(x*x+1), P(x)).compose(P(x*x))
                for h in (f, T.exquo(f))]
        W = P(s.cyclotomic_poly(3*p,x)+s.cyclotomic_poly(6*p,x))
        C = P(x**8-x**4+1) if p%24 in (5,19) else P(1)
        assert W == 2*C*F*G
        print("COUNTEREXAMPLE:", (3*p,6*p), "cyclotomic product:", C.as_expr(),
              "stripped factors:", F.as_expr(), (2*G).as_expr(), flush=True)
        break
    # T is irreducible. Its root in (2cos(2pi/p),2) survives stripping:
    # the unstripped trace is 3 at angle zero and -4cos(pi/p)-1 at 2pi/p,
    # and neither stripped factor vanishes in that interval for p>12.
    # Thus U^2-zU+1 has negative discriminant in a real embedding of Q(z).
    ws = []
    try:
        signal.alarm(5)
        for r in (2,3,p):
            ws.append(power_obstruction(p,r))
    except Budget:
        pass
    finally:
        signal.alarm(0)
    if len(ws) == 3 and all(ws):
        done.append(p)
        print("certified", p, "trace degree", T.degree(),
              "(q,t,tN',power residue) for 2,3,p:", ws, flush=True)
    else:
        pending.append((p, ws))
print("All heights certified for", done, "\nunresolved:", pending, flush=True)
```
