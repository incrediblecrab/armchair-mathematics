```python
from sympy import Poly, ZZ, cyclotomic_poly, expand, factor_list, symbols

x, z, p, t = symbols("x z p t", integer=True)
D = 2*p + 1
edge = {0: -2, 2: -1, D-1: -1, D: 1}
N = edge | {p+1: 2, p+2: 1}

def moment(w):
    return expand(sum(i*c for i, c in w.items()))

# Uniform computation for p >= 11. Write L_i=w_i, R_i=w_(D-i),
# 0 <= i <= p. At lag D-k, k <= p, the target is [z^k] L(z)R(z).
base = expand((-2-z**2)*(1-z))
target_product = expand((-2-z**2)*(1-z+z**(p-1)+2*z**p))
print("N edge product:", target_product)
print("W(1)=0 and |W'(1)|=|N'(1)| =", moment(N))
assert sum(N.values()) == 0 and moment(N) == 3*(p+1)

def choices(delta, energy, subtotal):
    for a in range(-2, 3):
        for b in range(-2, 3):
            rem = energy-a*a-b*b
            if a-2*b == delta and rem >= abs(subtotal+a+b):
                yield a, b, rem

def step(states, k):
    out = []
    for L, R, energy in states:
        known = sum(L[i]*R[k-i] for i in range(1, k))
        for a, b, rem in choices(int(base.coeff(z, k))-known, energy, sum(L)+sum(R)):
            out.append((L+(a,), R+(b,), rem))
    return out

states = [((-2,), (1,), 7)]
for k in (1, 2):
    states = step(states, k)
print("Survivors after k=2 (L, R, unused energy):", states)
clean = ((-2, 0, -1), (1, -1, 0), 5)
assert clean in states
rest = [s for s in states if s != clean]
assert all(e < 5 for L, R, e in rest)
for k in range(3, 9):
    rest = step(rest, k)
print("Other branches surviving through k=8:", rest)

# A first nonzero pair at a matched lag satisfies a=2b and costs >=5.
# On the clean branch this spends everything, and W(1)=0 forces b=1.
b = symbols("b", integer=True)
assert sum(edge.values())+3*b == 3*b-3
hidden_moment = expand(moment(edge)+2*t+(D-t))
assert hidden_moment == 2*p+t
print("Clean branch, first hidden pair at 3 <= t <= p-2:",
      "W'(1) =", hidden_moment, "; required absolute value =", moment(N),
      "; positive deficit =", expand(moment(N)-hidden_moment))

def as_expr(v):
    return sum(c*z**i for i, c in enumerate(v))

# Both surviving edge products equal base *exactly*, not just through k=8.
# Hence all intervening lags up to k=p-2 match with zero pairs.
# Energy <5 forbids a hidden pair on every branch except clean, handled above.
tails = []
for L, R, e in [clean] + rest:
    assert expand(as_expr(L)*as_expr(R)-base) == 0
    subtotal = sum(L)+sum(R)
    for a, b, e1 in choices(-2, e, subtotal):  # k=p-1
        delta = -4-a*R[1]-b*L[1]               # k=p
        for c, d, e2 in choices(delta, e1, subtotal+a+b):
            if e2 == 0:
                tails.append((L, R, (a, b), (c, d)))
print("All completions for p >= 11 (prefix L,R; pairs at p-1,p):", tails)
assert tails == [(clean[0], clean[1], (0, 1), (0, 2))]

# Small primes, including the collision at 2 and the different formula at 3.
for q in (2, 3, 5, 7):
    S = (cyclotomic_poly(q, x, polys=True) +
         cyclotomic_poly(3*q, x, polys=True)).set_domain(ZZ)
    unit, factors = factor_list(S)
    print("p =", q, "unit =", unit, "irreducible factors (degree, multiplicity, cyclotomic):",
          [(f.degree(), n, f.is_cyclotomic) for f, n in factors])
```
