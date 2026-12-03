```python
import sympy as sp

s, v, w, x = sp.symbols("s v w x", positive=True)
q = s**2
# v=q^(-r), w=q^(-t); the vertices are the r- and (r+1)-spaces
# of F_q^(2r+1), adjacent by inclusion.
k = (q/v - 1)/(q - 1)
theta = s*(1/v - 1)/(q - 1)
c_even = (1/w - 1)/(q - 1)
c_odd = (q/w - 1)/(q - 1)

def E(w):
    return (s-v)*(1-w)/((s-1)*(1-v))

def O(w):
    return 1 + E(w)/s

def check(expr):
    assert sp.cancel(expr) == 0

# Check both rows of (7) symbolically, including the boundary rows
# where the coefficient of the out-of-range layer vanishes.
for prev, cur, nxt, c in [
    (O(q*w), E(w), O(w), c_even),
    (E(w), O(w), E(w/q), c_odd),
]:
    check((k-c)*(nxt-cur) - c*(cur-prev) - k + (k-theta)*cur)
check(E(1))
check(O(1)-1)

Sd = sp.factor(O(v))
z = sp.factor((Sd-E(v))/Sd)
R = sp.factor((E(v)-O(q*v))/(Sd-E(v)))
A = sp.factor((1+R)*z)
B = sp.factor(R*z/(1-z))
g = (1/v-1)/(q-1)          # [r]_q
m = (s/v-1)/(s-1)          # [d]_s
n = (q/v-1)/(s-1)          # [d+1]_s
check(z - 1/n)
check(R - (s + q-1 + 1/g))
check(s*g*A - (1-z))
check(s*B - (1/g - 1/m))
print("All-r identities: z=1/[d+1]_s, R=q+s-1+1/[r]_q,",
      "(1+R)z=(1-z)/(s[r]_q), Rz/(1-z)=(1/[r]_q-1/[d]_s)/s")

# Independently identify theta_1 for the entire diameter-five subfamily.
k2 = 1+q+q**2
c = [0, 1, 1, 1+q, 1+q, k2]
L = sp.zeros(6)
for i in range(6):
    if i:
        L[i,i-1] = c[i]
    if i < 5:
        L[i,i+1] = k2-c[i]
p = L.charpoly(x).as_expr()
check(p - (x**2-k2**2)*(x**2-q*(1+q)**2)*(x**2-q**2))
print("r=2 layer eigenvalues: ±(1+q+q²), ±sqrt(q)(1+q), ±q")

rank2 = lambda f: sp.factor(f.subs(v, s**-4))
print("r=2 limits (q^(5/2) z, R/q, q^(3/2) Rz):",
      tuple(sp.limit(rank2(f), s, sp.oo) for f in (s**5*z, R/q, s**3*R*z)))

for root in (2, 16):
    at = lambda f: rank2(f).subs(s, root)
    scores = tuple(at(i**2/S) for i, S in [(3,O(q*v)), (4,E(v)), (5,Sd)])
    assert scores[2] > scores[1] > scores[0]
    print(f"r=2 q={root**2}: (z,R)={(at(z),at(R))};",
          f"tail fractions={(at(A),at(B))}; (T3,T4,T5)={scores}")
```
