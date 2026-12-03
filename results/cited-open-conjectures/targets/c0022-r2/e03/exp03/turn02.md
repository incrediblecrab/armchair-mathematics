```python
import sympy as sp

s, v, w = sp.symbols("s v w", positive=True)
q = s**2  # v=q^(-r), w=q^(-t)
k = (q/v-1)/(q-1)
theta = s*(1/v-1)/(q-1)

def check(expr):
    assert sp.cancel(expr) == 0

def E(w):
    return (s-v)*(1-w)/((s-1)*(1-v))

def O(w):
    return 1+E(w)/s

# Both parities of (7), including the first and last layer.
for prev, cur, nxt, c in [
    (O(q*w), E(w), O(w), (1/w-1)/(q-1)),
    (E(w), O(w), E(w/q), (q/w-1)/(q-1)),
]:
    check((k-c)*(nxt-cur)-c*(cur-prev)-k+(k-theta)*cur)
check(E(1))
check(O(1)-1)

# Positive consecutive differences for 1 >= w >= v.
check(O(w)-E(w) - (v/s+(s-v)*(w-v)/(s*(1-v))))
check(E(w/q)-O(w) - ((s-1)*v+(s-v)*w/s)/(s*(1-v)))

# Use the polynomial's own generator, without symbol-assumption mismatches.
k2 = 1+q+q**2
c = [0, 1, 1, 1+q, 1+q, k2]
L = sp.zeros(6)
for i in range(6):
    if i:
        L[i,i-1] = c[i]
    if i < 5:
        L[i,i+1] = k2-c[i]
p = L.charpoly()
x = p.gen
check(p.as_expr()-(x**2-k2**2)*(x**2-q*(1+q)**2)*(x**2-q**2))
print("Verified r=2 spectrum: ±(1+q+q²), ±sqrt(q)(1+q), ±q")

Sd = sp.factor(O(v))
z = sp.factor((Sd-E(v))/Sd)
R = sp.factor((E(v)-O(q*v))/(Sd-E(v)))
A, B = sp.factor((1+R)*z), sp.factor(R*z/(1-z))
g, m, n = (1/v-1)/(q-1), (s/v-1)/(s-1), (q/v-1)/(s-1)
check(Sd-(q-v)/(s*(s-1)))
check(z-1/n)
check(R-(q+s-1+1/g))
check(A-(1-z)/(s*g))
check(B-(1/g-1/m)/s)
check(s*z/v-(1-1/s)/(1-v/q))
check(R/q-(1+1/s-1/q+(1-1/q)*v/(1-v)))
print("Verified all-r tail identities and rescalings for q→∞.")

def rank2(f):
    return sp.factor(f.subs(v, s**-4))

print("r=2 limits (q^(5/2) z, R/q, q^(3/2) Rz):",
      tuple(sp.limit(rank2(f), s, sp.oo) for f in (s**5*z, R/q, s**3*R*z)))

for root in (2, 16):
    def at(f):
        return rank2(f).subs(s, root)
    scores = tuple(at(i**2/S) for i, S in [(3,O(q*v)), (4,E(v)), (5,Sd)])
    assert scores[2] > scores[1] > scores[0]
    assert at(A) < sp.Rational(16,25) and at(B) < sp.Rational(7,16)
    print(f"r=2 q={root**2}: (z,R)={(at(z),at(R))};",
          f"(A,B)={(at(A),at(B))}; (T3,T4,T5)={scores}")
```
