```python
import sympy as S

t, z = S.symbols("t z", positive=True)
q, N = t**2, t**2 - 1

# t=2^(s/2). For each b != 0 the quadratic form has radical size
# 4 if b is a cube, 1 otherwise: its radical equation is b^2*x^4=b*x.
# Over all linear terms a, the Walsh sums are 0 or +/-h.
# Their first and second power sums are q and q^2, respectively.
walsh = {q: 1, 0: q-1}
for h, nb in [(2*t, N/3), (t, 2*N/3)]:
    nonzero = q**2/h**2
    walsh[0] += nb*(q-nonzero)
    for sign in (-1, 1):
        walsh[sign*h] = nb*(nonzero + sign*q/h)/2
assert S.simplify(sum(walsh.values()) - q**2) == 0

# N-2*wt(codeword) = WalshSum-1 since the zero coordinate is omitted.
w = S.symbols("w")
K = [S.Integer(1), w-1]
for i in range(2, 6):
    K.append(S.expand(((w-1)*K[-1] - (N-i+2)*K[-2])/i))
dual = [S.factor(sum(n*k.subs(w,v) for v,n in walsh.items())/q**2)
        for k in K]
M = dual[5]
print("MacWilliams B_0 through B_5:", dual)
assert dual[:5] == [1, 0, 0, 0, 0] and S.factor(M-N*(q-4)**2/120) == 0

# Coordinate transitivity makes one-point inclusion counts constant.
# Thus shell-2 radiality of the theta1 projector requires a constant
# integer number of weight-5 supports through each unordered pair.
lam = S.factor(20*M/(N*(N-1)))
print("required pair-incidence number:", lam)
print("6*(q-2)*lambda - (q-2)*(q-6) =", S.expand(S.cancel(
    6*(q-2)*lam - (q-2)*(q-6))))
for s in (4, 8, 12, 16):
    T = 1 << (s//2)
    print("s, delta, M, required lambda:", s, T*T//2-T, M.subs(t,T), lam.subs(t,T))

# On a shortest all-ones representative, W=|leader intersect dual support|
# is 1,3,5, so nu=E[W(W-1)] <= 5*(mu-1). This gives rigorous lower
# bounds on BOTH margins without assuming that pair incidences are uniform.
L = q/2-t-1
mu = 5*L/N
v = S.symbols("nu")
p2 = 1-2*mu/L+2*v/(L*(L-1))
for k, pk in [(L, 1), (L-1, 1-mu/L)]:
    scaled = S.factor(L*(((L-2)/k)**2*pk-p2))
    lower = S.factor(scaled.subs(v, 5*(mu-1)))
    upper = S.factor(scaled.subs(v, 0))
    num, den = S.fraction(S.factor(lower.subs(t, z+16)))
    assert all(c > 0 for p in (num, den) for c in S.Poly(p,z).all_coeffs())
    print("k-L:", S.simplify(k-L), "scaled lower bound at s=8:", lower.subs(t,16),
          "positive for all t>=16; limits of bounds:",
          S.limit(lower,t,S.oo), S.limit(upper,t,S.oo))
```
