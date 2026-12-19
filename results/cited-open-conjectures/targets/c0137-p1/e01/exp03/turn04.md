```python
from collections import Counter
import sympy as s

x = s.symbols("x")
def phi(d):
    return s.cyclotomic_poly(d, x, polys=True).set_domain(s.ZZ)

for p in (2, 131):
    a, b = phi(462), phi(2*p)
    f = a+b
    gap = abs(a.degree()-b.degree())
    C = f.gcd(s.Poly(x**gap-1, x, domain=s.ZZ))
    R = f.exquo(C)
    unit, factors = R.factor_list()
    assert C*unit*s.prod(g**e for g,e in factors) == f
    print("p, gap, C, rational factorization of R (unit, degrees/multiplicities):",
          p, gap, C.as_expr(), unit, [(g.degree(),e) for g,e in factors], flush=True)
    if sum(e for _,e in factors) > 1:
        G = factors[0][0]
        print("split G, R/G:", G.all_coeffs(), R.exquo(G).all_coeffs(), flush=True)

# Check the uniform first 43 steps without any degree-dependent pruning.
def subset_sums(ds):
    a = [0]
    for d in ds:
        a += [d+j for j in a]
    return a

A = Counter(subset_sums((3,7,11,231)))
B = Counter(subset_sums((21,33,77)))
low = A+B
assert max(low) == 252 and max(B) == 131
L0 = {i:a for i,a in low.items() if i <= 43}
H0 = {131-i:a for i,a in B.items() if 131-i <= 43}
def known(L,H,k):
    return sum(a*H.get(k-i,0) for i,a in L.items() if 0 < i < k)

states = [({0:2},{0:1},2)]
layers = {}
for k in range(1,44):
    tk = sum(a*H0.get(k-i,0) for i,a in L0.items())
    nxt = []
    for L,H,b in states:
        need = tk-known(L,H,k)
        for h in (-1,0,1,2):
            l = need-2*h
            b1 = b-l*(l-1)-h*(h-1)
            if b1 >= 0:
                nxt.append((L|({k:l} if l else {}), H|({k:h} if h else {}), b1))
    states = nxt
    if k in (21,25,42,43):
        layers[k] = len(states)
    if k == 42:
        for L,H,b in states:
            deltaL = {i:L.get(i,0)-L0.get(i,0) for i in range(43) if L.get(i,0)!=L0.get(i,0)}
            deltaH = {i:H.get(i,0)-H0.get(i,0) for i in range(43) if H.get(i,0)!=H0.get(i,0)}
            t43 = sum(a*H0.get(43-i,0) for i,a in L0.items())
            print("depth 42: deviations from F,F*, remaining budget, required l+2h at 43:",
                  deltaL, deltaH, b, t43-known(L,H,43), flush=True)
assert states == [(L0,H0,0)]
print("uniform outer coefficients through 43:", sorted(L0.items()), sorted(H0.items()))
print("uniform unpruned layer widths:",layers,flush=True)
```
